import QSat.Scales
import Mathlib.Algebra.Order.BigOperators.Expect

/-! # From the transcript entropy budget to Theorem 3 (§4.6) -/
namespace QSat
open Finset Real
open scoped BigOperators
noncomputable section

def overlapCoefficient : ℝ := log 2 - 0.02
def matchCoefficient : ℝ := log (3/2)
def gain : ℝ := (3 * overlapCoefficient / 4 - matchCoefficient) / 2

theorem gain_gt : 0.049 < gain := by
  unfold gain overlapCoefficient matchCoefficient
  rw [log_div (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]

namespace ProbeModel
variable {m d p D₀ r : ℕ} (M : ProbeModel m d p D₀ r)
def scaleLoss (w : Word m) (i : Fin m) (j : Bool) := Dyadic.mass (M.detection w i j)
def overlapLoss (w : Word m) (i : Fin m) (j : Bool) := Dyadic.mass (fun l => (M.detection w i j l)^2)
def budgetTerm (w : Word m) (i : Fin m) : ℝ :=
  overlapCoefficient / 2 * M.overlapLoss w i (!(w i)) -
    matchCoefficient / 2 * (M.scaleLoss w i (!(w i)) + M.scaleLoss w i (w i)) -
    5 * M.scaleLoss w i (w i)

theorem budgetTerm_lower (hd : 0 < d) (w : Word m) (i : Fin m) :
    gain / (8 * (Dyadic.K : ℝ) * d) * M.best w i (!(w i)) -
      (4*(5 + matchCoefficient/2)) * M.best w i (w i) ≤ M.budgetTerm w i := by
  have hα : 0 ≤ overlapCoefficient / 2 := by
    unfold overlapCoefficient
    linarith [Real.log_two_gt_d9]
  have hc : 0 ≤ 5 + matchCoefficient/2 := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3/2)
    dsimp [matchCoefficient]; linarith
  have hgain : 0 ≤ gain := le_trans (by norm_num) gain_gt.le
  obtain ⟨hg,_,hs⟩ := M.detection_estimates w i (!(w i)) hd
  obtain ⟨_,ht,_⟩ := M.detection_estimates w i (w i) hd
  have h₁ := mul_le_mul_of_nonneg_left hg hgain
  have h₂ := mul_le_mul_of_nonneg_left ht hc
  have h₃ := mul_le_mul_of_nonneg_left hs hα
  change _ ≤ overlapCoefficient / 2 * Dyadic.mass _ -
    matchCoefficient/2 * (Dyadic.mass _ + Dyadic.mass _) - 5*Dyadic.mass _
  rw [div_mul_eq_mul_div]
  rw [show gain * (M.best w i (!(w i)) / (8 * (Dyadic.K : ℝ) * d)) =
    gain * M.best w i (!(w i)) / (8 * (Dyadic.K : ℝ) * d) by ring] at h₁
  unfold gain at h₁ ⊢
  linarith only [h₁,h₂,h₃]

end ProbeModel

/-- Equation (4.6), with expectations over words and probabilities over
probe identities in their respective positions. -/
def TreeBudget (d D₀ p : ℕ) : Prop :=
  ∃ C₀ : ℝ, ∀ (m r : ℕ) (M : ProbeModel m d p D₀ r),
    (𝔼 w : Word m, ∑ i, M.budgetTerm w i) ≤ C₀

theorem pairedComparison_of_treeBudget {d D₀ p : ℕ} (hd : 0 < d) (htree : TreeBudget d D₀ p) :
    PairedComparison d D₀ p := by
  obtain ⟨C₀,h⟩ := htree
  let a := gain / (8 * (Dyadic.K : ℝ) * d)
  let c := 4*(5 + matchCoefficient/2)
  let C := max 1 (max C₀ c / a)
  have hgain : 0 < gain := lt_trans (by norm_num) gain_gt
  have hK : (0:ℝ) < Dyadic.K := by norm_num [Dyadic.K]
  have ha : 0 < a := by dsimp [a]; positivity
  have hh : max C₀ c ≤ C * a := (div_le_iff₀ ha).mp (le_max_right _ _)
  have hc₀ := (le_max_left C₀ c).trans hh
  have hc := (le_max_right C₀ c).trans hh
  refine ⟨C, le_max_left _ _, ?_⟩
  intro m r M
  let T (w : Word m) := ∑ i, M.best w i (w i)
  let G (w : Word m) := ∑ i, M.best w i (!(w i))
  have hpoint (w : Word m) : a*G w-c*T w ≤ ∑ i, M.budgetTerm w i := by
    simpa only [G,T, a,c, mul_sum, sum_sub_distrib] using
      sum_le_sum (s := univ) (fun i _ => M.budgetTerm_lower hd w i)
  have havg := (expect_le_expect (s := univ) (fun w _ => hpoint w)).trans (h m r M)
  have hlin : (𝔼 w : Word m, (a*G w-c*T w)) = a*(𝔼 w : Word m, G w)-c*(𝔼 w : Word m, T w) := by
    simp only [Fintype.expect_eq_sum_div_card, sum_sub_distrib, ← mul_sum]
    ring
  rw [hlin] at havg
  have ht : 0 ≤ 𝔼 w : Word m, T w := by
    apply Finset.expect_nonneg
    exact fun w _ => sum_nonneg (fun i _ => (M.best_mem_unit hd w i (w i)).1)
  change (𝔼 w : Word m, G w) ≤ C*(1+𝔼 w : Word m, T w)
  apply le_of_mul_le_mul_left (a := a) _ ha
  linarith [mul_le_mul_of_nonneg_right hc ht]

end
end QSat

