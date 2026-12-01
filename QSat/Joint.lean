import QSat.Evaluation
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Submultiplicativity for two feature vectors (Lemma 4) -/
namespace QSat.Evaluation
open Finset MvPolynomial Module Submodule
open scoped Pointwise
noncomputable section
variable {Ω σ τ : Type*}

private theorem degree_mono (u : Ω → σ → ℂ) (T : Finset Ω) {l j : ℕ} (h : l ≤ j) :
    space u T l ≤ space u T j := by
  rintro x ⟨f, hf, hx⟩
  exact ⟨f, hf.trans h, hx⟩

variable (u : Ω → σ → ℂ) (v : Ω → τ → ℂ) (T : Finset Ω)

private def prevSpace : ℕ → Submodule ℂ (T → ℂ)
  | 0 => ⊥
  | l+1 => space u T l

private theorem decomposition (l : ℕ) : ∃ L, Disjoint (prevSpace u T l) L ∧
    prevSpace u T l ⊔ L = space u T l := by
  apply IsModularLattice.exists_disjoint_and_sup_eq
  cases l with
  | zero => exact bot_le
  | succ l => exact degree_mono u T (Nat.le_succ _)

private def layer (l : ℕ) := (decomposition u T l).choose

private def inc (l : ℕ) := finrank ℂ (layer u T l)

private theorem rank_layer (l : ℕ) :
    rank u T l = finrank ℂ (prevSpace u T l) + inc u T l := by
  obtain ⟨hd, hs⟩ := (decomposition u T l).choose_spec
  have h := Submodule.finrank_sup_add_finrank_inf_eq (prevSpace u T l) (layer u T l)
  change prevSpace u T l ⊔ layer u T l = _ at hs
  change Disjoint (prevSpace u T l) (layer u T l) at hd
  rw [hs, hd.eq_bot, finrank_bot, add_zero] at h
  exact h

private theorem dim_product (L M : Submodule ℂ (T → ℂ)) :
    finrank ℂ (L * M) ≤ finrank ℂ L * finrank ℂ M := by
  classical
  let b := Module.finBasis ℂ L
  let c := Module.finBasis ℂ M
  let f := L.subtype ∘ b
  let g := M.subtype ∘ c
  have hL : L = span ℂ (Set.range f) := by
    change L = span ℂ (Set.range (L.subtype ∘ b))
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hM : M = span ℂ (Set.range g) := by
    change M = span ℂ (Set.range (M.subtype ∘ c))
    rw [Set.range_comp, Submodule.span_image, c.span_eq, Submodule.map_subtype_top]
  let z (ij : Fin (finrank ℂ L) × Fin (finrank ℂ M)) := f ij.1 * g ij.2
  have hset : Set.range f * Set.range g = Set.range z := by
    ext w
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i,j), rfl⟩
    · rintro ⟨⟨i,j⟩, rfl⟩
      exact ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
  have he : L*M = span ℂ (Set.range z) := by
    calc
      _ = span ℂ (Set.range f) * span ℂ (Set.range g) := congrArg₂ (· * ·) hL hM
      _ = _ := by rw [Submodule.span_mul_span, hset]
  rw [he]
  change (Set.range z).finrank ℂ ≤ _
  simpa using finrank_range_le_card (R := ℂ) z

private theorem dim_sup (s : Finset ℕ) (W : ℕ → Submodule ℂ (T → ℂ)) :
    finrank ℂ ↥(s.sup W : Submodule ℂ (T → ℂ)) ≤ ∑ i ∈ s, finrank ℂ (W i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, sum_insert hi]
    exact (Submodule.finrank_add_le_finrank_add_finrank ..).trans (Nat.add_le_add_left ih _)

private def joint (w : Ω) : σ ⊕ τ → ℂ := Sum.elim (u w) (v w)

private theorem joint_rank (j : ℕ) :
    rank (joint u v) T j ≤ ∑ l ∈ range (j+1), inc u T l * rank v T (j-l) := by
  classical
  let W (l : ℕ) := layer u T l * space v T (j-l)
  let B := (range (j+1)).sup W
  have layer_mul {l r : ℕ} (h : l+r ≤ j) {x y : T → ℂ}
      (hx : x ∈ layer u T l) (hy : y ∈ space v T r) : x*y ∈ B :=
    (Finset.le_sup (f := W) (mem_range.mpr (by omega : l < j+1)))
      (Submodule.mul_mem_mul hx (degree_mono v T (by omega : r ≤ j-l) hy))
  have mul_bound (l r : ℕ) (h : l+r ≤ j) {x y : T → ℂ}
      (hx : x ∈ space u T l) (hy : y ∈ space v T r) : x*y ∈ B := by
    induction l generalizing x with
    | zero =>
      have hh := (decomposition u T 0).choose_spec.2
      change ⊥ ⊔ layer u T 0 = _ at hh
      rw [bot_sup_eq] at hh
      exact layer_mul h (hh.symm ▸ hx) hy
    | succ l ih =>
      have hh := (decomposition u T (l+1)).choose_spec.2
      change space u T l ⊔ layer u T (l+1) = _ at hh
      rw [← hh] at hx
      obtain ⟨x₀,h₀,x₁,h₁,rfl⟩ := Submodule.mem_sup.mp hx
      rw [add_mul]
      exact B.add_mem (ih (by omega) h₀) (layer_mul h h₁ hy)
  have incl : space (joint u v) T j ≤ B := by
    rintro x ⟨P, hP, hx⟩
    have rep : x = ∑ a ∈ P.support, fun w : T => eval (joint u v w.val) (monomial a (P.coeff a)) := by
      funext w
      simp only [hx, Finset.sum_apply, ← map_sum, ← P.as_sum]
    rw [rep]
    apply B.sum_mem
    intro a ha
    have degree := (MvPolynomial.le_totalDegree ha).trans hP
    generalize hc : P.coeff a = c
    obtain ⟨⟨a₁,a₂⟩, h⟩ := (Finsupp.sumFinsuppEquivProdFinsupp (α := σ) (β := τ) (γ := ℕ)).symm.surjective a
    change a₁.sumElim a₂ = a at h
    subst a
    let l := a₁.sum (fun _ e => e)
    let r := a₂.sum (fun _ e => e)
    have hlr : l+r ≤ j := by simpa only [l, r, Finsupp.sum_sumElim, Function.comp_def] using degree
    let x₁ (w : T) := eval (u w) (monomial a₁ c)
    let x₂ (w : T) := eval (v w) (monomial a₂ 1)
    have he : (fun w : T => eval (joint u v w.val) (monomial (a₁.sumElim a₂) c)) = x₁*x₂ := by
      funext w
      simp [x₁,x₂, MvPolynomial.eval_monomial, Finsupp.prod_sumElim, joint, Function.comp_def, mul_assoc]
    rw [he]
    exact mul_bound l r hlr ⟨_, totalDegree_monomial_le .., fun _ => rfl⟩
      ⟨_, totalDegree_monomial_le .., fun _ => rfl⟩
  exact (Submodule.finrank_mono incl).trans ((dim_sup T _ W).trans
    (sum_le_sum fun l _ => dim_product T (layer u T l) (space v T (j-l))))

private theorem weighted_layer {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    (∑' l : ℕ, ρ^l * (inc u T l : ℝ)) = weight u ρ T := by
  let a (l : ℕ) := ρ^l * (rank u T l : ℝ)
  let b (l : ℕ) := ρ^l * (inc u T l : ℝ)
  have sa : Summable a := summable_rank u hρ.le hρ' T
  have sb : Summable b := by
    apply Summable.of_nonneg_of_le (fun l => by dsimp [b]; positivity) _ sa
    intro l
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ.le _)
    exact_mod_cast (show inc u T l ≤ rank u T l by rw [rank_layer]; omega)
  have h0 : b 0 = a 0 := by
    have h := rank_layer u T 0
    rw [show prevSpace u T 0 = ⊥ by rfl, finrank_bot, zero_add] at h
    simp [a,b,h]
  have hsucc (l : ℕ) : b (l+1) = a (l+1) - ρ * a l := by
    have h := rank_layer u T (l+1)
    change rank u T (l+1) = rank u T l + inc u T (l+1) at h
    simp only [a,b,h,Nat.cast_add,pow_succ]
    ring
  have hb := sb.sum_add_tsum_nat_add 1
  have ha := sa.sum_add_tsum_nat_add 1
  simp only [sum_range_one,h0,hsucc] at hb
  rw [((summable_nat_add_iff 1).mpr sa).tsum_sub (sa.mul_left ρ), tsum_mul_left] at hb
  simp only [sum_range_one] at ha
  change (∑' l, b l) = (1-ρ) * ∑' l, a l
  linarith

/-- Lemma 4, R_(u,v)(T) ≤ R_u(T) R_v(T). -/
theorem lemma4 {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    weight (fun w => Sum.elim (u w) (v w)) ρ T ≤ weight u ρ T * weight v ρ T := by
  let a (l : ℕ) := ρ^l * (inc u T l : ℝ)
  let b (l : ℕ) := ρ^l * (rank v T l : ℝ)
  have sa : Summable (fun i => ‖a i‖) := by
    have hx := summable_rank u hρ.le hρ' T
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hx
    intro l
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ a l by dsimp [a]; positivity)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ.le _)
    exact_mod_cast (show inc u T l ≤ rank u T l by rw [rank_layer]; omega)
  have sb : Summable (fun i => ‖b i‖) := by
    simpa [b,Real.norm_eq_abs, abs_of_pos hρ] using summable_rank v hρ.le hρ' T
  have he (n : ℕ) : ρ^n * (rank (joint u v) T n : ℝ) ≤ ∑ l ∈ range (n+1), a l*b (n-l) := by
    have hh : (rank (joint u v) T n : ℝ) ≤
        ∑ l ∈ range (n+1), (inc u T l : ℝ) * rank v T (n-l) := by exact_mod_cast joint_rank u v T n
    apply (mul_le_mul_of_nonneg_left hh (pow_nonneg hρ.le n)).trans_eq
    rw [mul_sum]
    refine sum_congr rfl (fun l hl => ?_)
    have h : l + (n-l) = n := Nat.add_sub_of_le (by simpa using hl)
    dsimp [a,b]
    conv_lhs => rw [← h, pow_add]
    rw [h]
    ring
  have ht := (summable_rank (joint u v) hρ.le hρ' T).tsum_le_tsum he
    (hasSum_sum_range_mul_of_summable_norm sa sb).summable
  rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm sa sb] at ht
  change (1-ρ) * (∑' l, ρ^l * (rank (joint u v) T l : ℝ)) ≤ weight u ρ T * ((1-ρ) * ∑' l, b l)
  rw [show (∑' l, a l) = weight u ρ T from weighted_layer u T hρ hρ'] at ht
  linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hρ'.le)]

end
end QSat.Evaluation

