import QSat.Joint
import QSat.PolynomialTest
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Uniform control of the feature potential at the leaves (§§3.3, 4.2) -/
namespace QSat.Evaluation
open Finset MvPolynomial Module Real
noncomputable section
variable {Ω σ : Type*} (u : Ω → σ → ℂ)

theorem weight_mono {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) {S T : Finset Ω} (h : S ⊆ T) :
    weight u ρ S ≤ weight u ρ T := by
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hρ'.le)
  apply (summable_rank u hρ hρ' S).tsum_le_tsum _ (summable_rank u hρ hρ' T)
  exact fun j => mul_le_mul_of_nonneg_left (by exact_mod_cast rank_mono u h j) (pow_nonneg hρ j)

theorem one_le_weight {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) {T : Finset Ω} (h : T.Nonempty) :
    1 ≤ weight u ρ T := by
  have hg := summable_geometric_of_lt_one hρ hρ'
  have hh := hg.tsum_le_tsum (fun j => by
    exact le_mul_of_one_le_right (pow_nonneg hρ j) (by exact_mod_cast rank_pos u h j : (1:ℝ) ≤ rank u T j))
    (summable_rank u hρ hρ' T)
  have hc := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hρ'.le)
  rw [tsum_geometric_of_lt_one hρ hρ',mul_inv_cancel₀ (sub_pos.mpr hρ').ne'] at hc
  exact hc

private def monomialValue [Fintype σ] (T : Finset Ω) {j : ℕ}
    (a : σ → Fin (j+1)) (w : T) : ℂ := ∏ i, u w.val i ^ (a i).val

private theorem exponent_bound [Fintype σ] {P : MvPolynomial σ ℂ} {a : σ →₀ ℕ}
    (ha : a ∈ P.support) (i : σ) : a i ≤ P.totalDegree := by
  have h := MvPolynomial.le_totalDegree ha
  rw [Finsupp.sum_fintype] at h
  · exact (single_le_sum (f := fun i => a i) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h
  · simp

private theorem monomialValue_eq [Fintype σ] (T : Finset Ω) (a : σ →₀ ℕ) (c : ℂ)
    {j : ℕ} (h : ∀ i, a i ≤ j) :
    (fun w : T => eval (u w.val) (monomial a c)) =
      c • monomialValue u T (fun i => (⟨a i, Nat.lt_succ_of_le (h i)⟩ : Fin (j+1))) := by
  funext w
  rw [eval_monomial]
  change c * _ = c * ∏ i, u w.val i ^ a i
  congr 1
  apply Finsupp.prod_fintype
  simp

/-- Counting monomials coordinatewise gives a word-independent upper bound. -/
theorem rank_coordinate_bound [Fintype σ] (T : Finset Ω) (j : ℕ) :
    rank u T j ≤ (j+1)^(Fintype.card σ) := by
  classical
  let E := monomialValue u T (j := j)
  let S : Finset (T → ℂ) := (univ : Finset (σ → Fin (j+1))).image E
  let L := Submodule.span ℂ (S : Set (T → ℂ))
  have hSL : space u T j ≤ L := by
    rintro g ⟨P,hP,hg⟩
    have rep : g = ∑ a ∈ P.support, fun w : T => eval (u w.val) (monomial a (P.coeff a)) := by
      funext w
      simp only [hg,Finset.sum_apply,←map_sum,←P.as_sum]
    rw [rep]
    apply L.sum_mem
    intro a ha
    rw [monomialValue_eq u T a (P.coeff a) (fun i => (exponent_bound ha i).trans hP)]
    let b (i : σ) : Fin (j+1) := ⟨a i,Nat.lt_succ_of_le ((exponent_bound ha i).trans hP)⟩
    have hb : E b ∈ S := mem_image_of_mem E (mem_univ b)
    exact L.smul_mem _ (Submodule.subset_span (s := (S : Set (T → ℂ))) hb)
  calc
    _ ≤ finrank ℂ L := Submodule.finrank_mono hSL
    _ ≤ S.card := finrank_span_finset_le_card S
    _ ≤ (univ : Finset (σ → Fin (j+1))).card := card_image_le
    _ = _ := by simp

/-- A finite constant, uniform in the word set and its cardinality. -/
def coordinateCap (p : ℕ) (ρ : ℝ) := (1-ρ) * ∑' j : ℕ, ρ^j * (j+1:ℝ)^p

theorem weight_le_coordinateCap [Fintype σ] {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (T : Finset Ω) :
    weight u ρ T ≤ coordinateCap (Fintype.card σ) ρ := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one (Fintype.card σ)
    (show ‖ρ‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos hρ])
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_right ρ⁻¹
  have hp : Summable fun j : ℕ => ρ^j * (j+1:ℝ)^(Fintype.card σ) := by
    apply ht.congr
    intro j
    simp only [Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hρ'.le)
  apply (summable_rank u hρ.le hρ' T).tsum_le_tsum _ hp
  intro j
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast rank_coordinate_bound u T j) (pow_nonneg hρ.le j)

end
end QSat.Evaluation
