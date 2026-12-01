import QSat.Model
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots

/-! # Moment-curve directions (Proposition 6)

Directions can be left unnormalized because the orthogonal projector is
specified by its range. -/

namespace QSat
open Finset Polynomial
noncomputable section
variable {d : ℕ}

def moment (hd : 0 < d) (a : ℕ) : State d :=
  ⟨fun i => (a : ℂ) ^ (i : ℕ), fun h => by
    have e := congrFun h ⟨0, hd⟩
    simp at e⟩

abbrev amplitude (z : State d) (a : ℕ) : ℂ :=
  (Polynomial.ofFn d z.val).eval (a : ℂ)

theorem moment_amplitude (hd : 0 < d) (z : State d) (a : ℕ) :
    (∑ b, z.val b * star ((moment hd a).val b)) = amplitude z a := by
  classical
  simp [amplitude, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, moment]

theorem moment_root_count {α : Type*} (T : Finset α) (f : α → ℕ)
    (hf : Function.Injective f) (z : State d) (hd : 0 < d) :
    (T.filter fun a => amplitude z (f a) = 0).card < d := by
  classical
  let p := Polynomial.ofFn d z.val
  have hp : p ≠ 0 := fun h => z.property ((Polynomial.injective_ofFn d) (h.trans (map_zero _).symm))
  let emb : α ↪ ℂ := ⟨fun a => (f a : ℂ), fun _ _ h => hf (Nat.cast_injective h)⟩
  let S := T.filter fun a => amplitude z (f a) = 0
  have hsub : (S.map emb).val ⊆ p.roots := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_val.mp hx)
    exact (Polynomial.mem_roots hp).mpr (Finset.mem_filter.mp ha).2
  have hh := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_map] at hh
  exact lt_of_le_of_lt hh (Polynomial.ofFn_natDegree_lt hd z.val)

theorem common_zero_state {α : Type*} (T : Finset α) (f : α → ℕ) (hT : T.card < d) :
    ∃ z : State d, ∀ a ∈ T, amplitude z (f a) = 0 := by
  classical
  let p : ℂ[X] := ∏ a ∈ T, (X - C (f a : ℂ))
  have hp : p ≠ 0 := (Polynomial.monic_prod_X_sub_C (fun a => (f a : ℂ)) T).ne_zero
  have hdeg : p.natDegree < d := by
    exact (Polynomial.natDegree_finsetProd_X_sub_C_eq_card T (fun a => (f a : ℂ))).trans_lt hT
  have hrep := Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg
  have hnz : Polynomial.toFn d p ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hrep
    exact hp hrep.symm
  refine ⟨⟨Polynomial.toFn d p, hnz⟩, ?_⟩
  intro a ha
  change (Polynomial.ofFn d (Polynomial.toFn d p)).eval _ = 0
  rw [hrep]
  simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_eq_zero ha (sub_self _)

end
end QSat

