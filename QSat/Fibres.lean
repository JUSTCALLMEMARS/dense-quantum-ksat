import QSat.Protocol
import QSat.Sibling
import QSat.GhostSample

/-! # Joint records, conditional supports, and averaged entropy budgets -/
namespace QSat
open Finset Real
open scoped Classical BigOperators
noncomputable section
variable {Ω X Y : Type*} [Fintype Ω]

def preimageCell (f : Ω → X) (x : X) := univ.filter fun w => f w = x
def classOf (f : Ω → X) (w : Ω) := preimageCell f (f w)

@[simp] theorem mem_classOf (f : Ω → X) (w v : Ω) : v ∈ classOf f w ↔ f v = f w := by
  simp [classOf,preimageCell]

@[simp] theorem same_class (f : Ω → X) (v w : Ω) : classOf f v = classOf f w ↔ f v = f w := by
  constructor
  · intro h
    exact (mem_classOf f w v).1 (h ▸ (mem_classOf f v v).2 rfl)
  · intro h
    simp [classOf,h]

@[simp] theorem classOf_class (f : Ω → X) (w : Ω) : classOf (classOf f) w = classOf f w := by
  ext v
  simp

theorem cell_entropy [Nonempty Ω] [Fintype X] (f : Ω → X) :
    ((Law.uniform Ω).map f).entropy = log (Fintype.card Ω) - 𝔼 w, log (classOf f w).card := by
  have hn : (0:ℝ) < Fintype.card Ω := by positivity
  have hm (w : Ω) : ((Law.uniform Ω).map f).mass (f w) =
      (classOf f w).card / (Fintype.card Ω : ℝ) := by
    change (∑ v, if f v = f w then (Fintype.card Ω : ℝ)⁻¹ else 0) = _
    simp [classOf,preimageCell,←sum_filter,div_eq_mul_inv]
  unfold Law.entropy
  rw [Law.map_mean,Law.uniform_mean]
  have he (w : Ω) : 0 < (classOf f w).card := card_pos.mpr ⟨w,(mem_classOf _ _ _).2 rfl⟩
  have he' (w : Ω) : log ((classOf f w).card / (Fintype.card Ω : ℝ)) =
      log (classOf f w).card - log (Fintype.card Ω) :=
    Real.log_div (by exact_mod_cast (he w).ne') hn.ne'
  simp_rw [hm, he']
  simp [expect_sub_distrib]

namespace Evaluation.Protocol
variable {σ : Type*} {D : ℕ} {u : Ω → σ → ℂ}

def record (Z : Ω → X) (P : X → Protocol u D) (w : Ω) :=
  classOf (fun v => (Z v,(P (Z v)).trace v)) w

theorem record_fibre (Z : Ω → X) (P : X → Protocol u D) {x : X} {w : Ω} (h : Z w = x) :
    record Z P w = (P x).fibre (preimageCell Z x) w := by
  subst x
  ext v
  simp only [record,mem_classOf,Prod.mk.injEq,fibre,mem_filter,preimageCell,mem_univ,true_and]
  exact and_congr_right (fun h => by rw [h])

theorem record_budget [Fintype X] [Nonempty Ω] (Z : Ω → X) (P : X → Protocol u D)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ((Law.uniform Ω).map (record Z P)).entropy + (𝔼 w, logWeight u ρ (record Z P w)) ≤
      ((Law.uniform Ω).map Z).entropy + (𝔼 w, logWeight u ρ (classOf Z w)) +
        (𝔼 w, (P (Z w)).cost ρ w) := by
  let A (w : Ω) := density u ρ (record Z P w) - (P (Z w)).cost ρ w
  let B (w : Ω) := density u ρ (classOf Z w)
  have hc (x : X) : (∑ w ∈ preimageCell Z x, A w) ≤ ∑ w ∈ preimageCell Z x, B w := by
    let T := preimageCell Z x
    have hl : ∑ w ∈ T, A w = ∑ w ∈ T, (density u ρ ((P x).fibre T w) - (P x).cost ρ w) := by
      apply sum_congr rfl
      intro w hw
      have hx : Z w = x := (mem_filter.mp hw).2
      simp only [A,record_fibre Z P hx,hx,T]
    have hr : ∑ w ∈ T, B w = content u ρ T := by
      rw [sum_congr rfl (g := fun _ => density u ρ T)]
      · simp [content]
      · intro w hw
        simp only [B,classOf,show Z w = x from (mem_filter.mp hw).2,T]
    exact hl.le.trans (((P x).budget ρ hρ hρ' T).trans_eq hr.symm)
  have hsum := sum_le_sum (s := univ) (fun x _ => hc x)
  unfold preimageCell at hsum
  rw [sum_fiberwise_of_maps_to (fun w _ => mem_univ (Z w)),
    sum_fiberwise_of_maps_to (fun w _ => mem_univ (Z w))] at hsum
  have hmean : (𝔼 w, A w) ≤ 𝔼 w, B w := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
  simp only [A,B,density,expect_sub_distrib] at hmean
  rw [cell_entropy,cell_entropy]
  have hclass (w : Ω) : classOf (record Z P) w = record Z P w := classOf_class _ w
  simp only [hclass]
  linarith

end Evaluation.Protocol
end
end QSat
