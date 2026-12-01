import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Evaluation spaces and restriction across a polynomial zero set (§3) -/
namespace QSat
namespace Evaluation
open Finset MvPolynomial Module
noncomputable section
variable {Ω σ : Type*} (u : Ω → σ → ℂ)

/-- The actual space of all polynomial evaluations of total degree at most j. -/
def space (S : Finset Ω) (j : ℕ) : Submodule ℂ (S → ℂ) where
  carrier := {v | ∃ f : MvPolynomial σ ℂ, f.totalDegree ≤ j ∧
    ∀ x : S, v x = eval (u x) f}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro v w ⟨f, hf, hv⟩ ⟨g, hg, hw⟩
    exact ⟨f+g, (totalDegree_add ..).trans (max_le hf hg), fun x => by simp [hv x, hw x]⟩
  smul_mem' := by
    rintro c v ⟨f, hf, hv⟩
    exact ⟨C c * f, (totalDegree_mul ..).trans (by simpa using hf),
      fun x => by simp [hv x]⟩

def rank (S : Finset Ω) (j : ℕ) : ℕ := finrank ℂ (space u S j)

theorem rank_le_card (S : Finset Ω) (j : ℕ) : rank u S j ≤ S.card := by
  simpa [rank] using (space u S j).finrank_le

variable {S T : Finset Ω}

def restrict (h : S ⊆ T) (j : ℕ) : space u T j →ₗ[ℂ] space u S j where
  toFun v := ⟨fun x => v.val ⟨x, h x.property⟩, by
    obtain ⟨f, hf, hv⟩ := v.property
    exact ⟨f, hf, fun x => hv ⟨x, h x.property⟩⟩⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem restrict_surj (h : S ⊆ T) (j : ℕ) : Function.Surjective (restrict u h j) := by
  rintro ⟨x, f, hf, hx⟩
  exact ⟨⟨fun w => eval (u w.val) f, f, hf, fun _ => rfl⟩, Subtype.ext (funext (fun _ => (hx _).symm))⟩

theorem rank_mono (h : S ⊆ T) (j : ℕ) : rank u S j ≤ rank u T j :=
  LinearMap.finrank_le_finrank_of_surjective (restrict_surj u h j)

theorem rank_pos (h : S.Nonempty) (j : ℕ) : 0 < rank u S j := by
  obtain ⟨x, hx⟩ := h
  have hm : (1 : S → ℂ) ∈ space u S j := ⟨1, by simp, by simp⟩
  have hne : (1 : S → ℂ) ≠ 0 := fun he => one_ne_zero (congrFun he ⟨x, hx⟩)
  exact Submodule.one_le_finrank_iff.mpr (fun he => hne (by simpa [he] using hm))

/-- Finite lists can be tested by a single linear combination, over ℂ. -/
theorem combine_tests (T : Finset Ω) {A l : ℕ} (g : Fin l → MvPolynomial σ ℂ)
    (hg : ∀ i, (g i).totalDegree ≤ A) :
    ∃ f : MvPolynomial σ ℂ, f.totalDegree ≤ A ∧
      ∀ w ∈ T, eval (u w) f ≠ 0 ↔ ∃ i, eval (u w) (g i) ≠ 0 := by
  classical
  let p (w : Ω) := Polynomial.ofFn l (fun i => eval (u w) (g i))
  let bad := T.biUnion fun w => (p w).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  let f := ∑ i : Fin l, C (t ^ (i : ℕ)) * g i
  refine ⟨f, totalDegree_finsetSum_le (fun i _ => (totalDegree_mul ..).trans (by simpa only [totalDegree_C, Nat.zero_add] using hg i)), ?_⟩
  intro w hw
  have hev : eval (u w) f = (p w).eval t := by
    simp [p, f, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, mul_comm]
  rw [hev]
  constructor
  · intro h
    by_contra! hz
    have he : (fun i => eval (u w) (g i)) = (0 : Fin l → ℂ) := funext hz
    simp [p, he] at h
  · rintro ⟨i, hi⟩ hz
    have hn : p w ≠ 0 := by
      intro hp
      have hh := (Polynomial.injective_ofFn l) (hp.trans (Polynomial.ofFn_zero l).symm)
      exact hi (congrFun hh i)
    exact ht (mem_biUnion.mpr ⟨w, hw, by simpa using (Polynomial.mem_roots hn).mpr hz⟩)

/-- The rank inequality on page 5. On the nonzero branch multiplication by
f is injective and its image vanishes on the zero branch. -/
theorem split_rank {A j : ℕ} (f : MvPolynomial σ ℂ) (hf : f.totalDegree ≤ A) (T : Finset Ω) :
    rank u (T.filter (fun w => eval (u w) f = 0)) (j + A) +
      rank u (T.filter (fun w => eval (u w) f ≠ 0)) j ≤ rank u T (j + A) := by
  classical
  let S₀ := T.filter fun w => eval (u w) f = 0
  let S₁ := T.filter fun w => eval (u w) f ≠ 0
  let r := restrict u (show S₀ ⊆ T from filter_subset _ _) (j + A)
  let extend (v : space u S₁ j) (w : T) :=
    if h : w.val ∈ S₁ then eval (u w.val) f * v.val ⟨w.val,h⟩ else 0
  have hmem (v : space u S₁ j) : extend v ∈ space u T (j + A) := by
    obtain ⟨g, hg, hval⟩ := v.property
    refine ⟨f * g, (totalDegree_mul ..).trans (by omega), fun w => ?_⟩
    by_cases h : w.val ∈ S₁
    · simp [extend, h, hval]
    · have hz : eval (u w.val) f = 0 := by simpa [S₁, w.property] using h
      simp [extend, h, hz]
  let M : space u S₁ j →ₗ[ℂ] space u T (j + A) :=
    { toFun := fun v => ⟨extend v, hmem v⟩
      map_add' := fun v w => Subtype.ext (funext (fun x => by by_cases h : x.val ∈ S₁ <;> simp [extend, h, mul_add]))
      map_smul' := fun c v => Subtype.ext (funext (fun x => by by_cases h : x.val ∈ S₁ <;> simp [extend, h, mul_left_comm])) }
  have hker (v : space u S₁ j) : M v ∈ LinearMap.ker r := by
    apply Subtype.ext
    funext x
    change extend v ⟨x.val, _⟩ = 0
    have hh := (mem_filter.mp x.property).2
    simp [extend, S₁, hh]
  let ink := M.codRestrict (LinearMap.ker r) hker
  have hinj : Function.Injective ink := by
    intro v w h
    apply Subtype.ext
    funext x
    let xT : T := ⟨x.val, (mem_filter.mp x.property).1⟩
    have he := congrArg (fun y : LinearMap.ker r => y.val.val xT) h
    change extend v xT = extend w xT at he
    have hx : eval (u x.val) f ≠ 0 := (mem_filter.mp x.property).2
    simpa [extend, xT, x.property, hx] using he
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  have hr := r.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (restrict_surj u _ _), finrank_top] at hr
  change finrank ℂ (space u S₀ (j + A)) + finrank ℂ (space u S₁ j) ≤ _
  unfold rank
  omega

def weight (ρ : ℝ) (T : Finset Ω) : ℝ := (1 - ρ) * ∑' j : ℕ, ρ ^ j * rank u T j

theorem summable_rank {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (T : Finset Ω) :
    Summable (fun j : ℕ => ρ ^ j * (rank u T j : ℝ)) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((summable_geometric_of_lt_one hρ hρ').mul_right (T.card : ℝ))
  exact fun j => mul_le_mul_of_nonneg_left (by exact_mod_cast rank_le_card u T j) (pow_nonneg hρ j)

theorem weight_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hT : T.Nonempty) :
    0 < weight u ρ T := by
  apply mul_pos (sub_pos.mpr hρ')
  exact (summable_rank u hρ.le hρ' T).tsum_pos (fun _ => by positivity)
    0 (by simpa using (show (0 : ℝ) < rank u T 0 by exact_mod_cast rank_pos u hT 0))

theorem weight_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (T : Finset Ω) :
    0 ≤ weight u ρ T :=
  mul_nonneg (sub_nonneg.mpr hρ') (tsum_nonneg (fun _ => by positivity))

theorem split_weight {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) {A : ℕ}
    (f : MvPolynomial σ ℂ) (hf : f.totalDegree ≤ A) (T : Finset Ω) :
    weight u ρ (T.filter fun w => eval (u w) f = 0) +
      ρ ^ A * weight u ρ (T.filter fun w => eval (u w) f ≠ 0) ≤ weight u ρ T := by
  classical
  let S₀ := T.filter fun w => eval (u w) f = 0
  let S₁ := T.filter fun w => eval (u w) f ≠ 0
  let a (S : Finset Ω) (j : ℕ) := ρ ^ j * (rank u S j : ℝ)
  have ha (S) : Summable (a S) := summable_rank u hρ.le hρ' S
  have hdiff := (ha T).sub (ha S₀)
  have hr (j : ℕ) : a S₀ j ≤ a T j := by
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ.le j)
    exact_mod_cast rank_mono u (show S₀ ⊆ T from filter_subset _ _) j
  have hstep (j : ℕ) : ρ ^ A * a S₁ j ≤ a T (j + A) - a S₀ (j + A) := by
    have hraw : (rank u S₀ (j+A) : ℝ) + rank u S₁ j ≤ rank u T (j+A) := by
      exact_mod_cast split_rank (j := j) u f hf T
    have := mul_le_mul_of_nonneg_left hraw (pow_nonneg hρ.le (j+A))
    dsimp [a]
    rw [pow_add] at this ⊢
    linarith
  have hsum := ((ha S₁).mul_left (ρ ^ A)).tsum_le_tsum_of_inj (fun j => j + A)
    (fun _ _ h => Nat.add_right_cancel h) (fun j _ => sub_nonneg.mpr (hr j)) hstep hdiff
  rw [tsum_mul_left, (ha T).tsum_sub (ha S₀)] at hsum
  have hh := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hρ'.le)
  change (1-ρ) * (∑' j, a S₀ j) + ρ ^ A * ((1-ρ) * ∑' j, a S₁ j) ≤ (1-ρ) * ∑' j, a T j
  linarith

end
end Evaluation
end QSat

