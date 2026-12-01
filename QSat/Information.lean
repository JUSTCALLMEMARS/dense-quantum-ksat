import QSat.Entropy
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-! # Laws of observations and mutual information as finite sums (§§2.3, 4.3) -/

namespace QSat.Law
open Finset Real
open scoped BigOperators
noncomputable section
variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]

open scoped Classical in
def map (P : Law Ω) (f : Ω → X) : Law X where
  mass x := ∑ w, if f w = x then P.mass w else 0
  nonneg x := sum_nonneg (fun w _ => by split_ifs <;> simp [P.nonneg])
  total := by rw [sum_comm]; simpa using P.total

theorem map_mean (P : Law Ω) (f : Ω → X) (g : X → ℝ) :
    (P.map f).mean g = P.mean (fun w => g (f w)) := by
  classical
  simp only [mean, map, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem mass_le_image (P : Law Ω) (f : Ω → X) (w : Ω) :
    P.mass w ≤ (P.map f).mass (f w) := by
  classical
  change _ ≤ ∑ t, if f t = f w then P.mass t else 0
  exact (show P.mass w = (if f w = f w then P.mass w else 0) by simp).le.trans
    (Finset.single_le_sum (f := fun t => if f t = f w then P.mass t else 0)
      (fun t _ => by split_ifs <;> simp [P.nonneg]) (mem_univ w))

theorem map_support (P : Law Ω) (f : Ω → X) (x : X) :
    0 < (P.map f).mass x ↔ ∃ w, 0 < P.mass w ∧ f w = x := by
  classical
  constructor
  · intro h
    by_contra! hn
    change 0 < ∑ w, if f w = x then P.mass w else 0 at h
    have hh (w : Ω) : (if f w = x then P.mass w else 0) = 0 := by
      split_ifs with hw
      · apply le_antisymm _ (P.nonneg w)
        exact le_of_not_gt (fun hp => hn w hp hw)
      · rfl
    simp [hh] at h
  · rintro ⟨w,hw,rfl⟩
    exact lt_of_lt_of_le hw (P.mass_le_image f w)

def independent (P : Law X) (Q : Law Y) : Law (X × Y) where
  mass z := P.mass z.1 * Q.mass z.2
  nonneg z := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, Q.total, mul_one, P.total]

theorem independent_mean (P : Law X) (Q : Law Y) (f : X × Y → ℝ) :
    (P.independent Q).mean f = Q.mean (fun y => P.mean (fun x => f (x,y))) := by
  simp only [independent, mean, Fintype.sum_prod_type, mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

def uniform (X : Type*) [Fintype X] [Nonempty X] : Law X where
  mass _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

theorem uniform_mean [Nonempty X] (f : X → ℝ) : (uniform X).mean f = 𝔼 x : X, f x := by
  simp only [mean,uniform,←mul_sum,Fintype.expect_eq_sum_div_card]
  ring

def mutualInformation (P : Law Ω) (f : Ω → X) (g : Ω → Y) : ℝ :=
  (P.map f).entropy + (P.map g).entropy - (P.map (fun w => (f w,g w))).entropy

/-- Equation (2.1) for two observations of the same finite law. -/
theorem mutual_eq_KL (P : Law Ω) (f : Ω → X) (g : Ω → Y) :
    ((P.mutualInformation f g : ℝ) : WithTop ℝ) = (P.map (fun w => (f w,g w))).relativeEntropy
      ((P.map f).independent (P.map g)) := by
  classical
  let J := P.map (fun w => (f w,g w))
  let L := P.map f
  let R := P.map g
  have hdom (z : X×Y) (hz : 0 < J.mass z) : 0 < (L.independent R).mass z := by
    obtain ⟨w,hw,rfl⟩ := (P.map_support _ _).mp hz
    exact mul_pos (hw.trans_le (P.mass_le_image f _)) (hw.trans_le (P.mass_le_image g _))
  change _ = J.relativeEntropy (L.independent R)
  rw [relativeEntropy, if_pos hdom, WithTop.coe_eq_coe]
  unfold mutualInformation entropy
  rw [map_mean, map_mean, map_mean]
  change _ = (P.map _).mean _
  rw [map_mean]
  simp only [mean, ← Finset.sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  by_cases hw : 0 < P.mass w
  · have hJ := hw.trans_le (P.mass_le_image (fun w => (f w,g w)) w)
    have hL := hw.trans_le (P.mass_le_image f w)
    have hR := hw.trans_le (P.mass_le_image g w)
    change _ = P.mass w * log (J.mass (f w,g w) / (L.mass (f w)*R.mass (g w)))
    rw [log_div hJ.ne' (mul_pos hL hR).ne', log_mul hL.ne' hR.ne']
    ring
  · have hz := le_antisymm (le_of_not_gt hw) (P.nonneg w)
    simp [hz]

end
end QSat.Law

