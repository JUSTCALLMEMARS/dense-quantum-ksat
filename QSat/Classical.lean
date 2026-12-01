import QSat.Model

/-! # Classical labels and diagonal quantum constraints (§6.3) -/

namespace QSat
open Finset Instance
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k d : ℕ}

structure ClassicalCSP (V : Type*) [Fintype V] [DecidableEq V] (k d : ℕ) where
  forbidden : (e : Finset V) → (e → Fin d) → Prop
  absent : ∀ e, e = ∅ ∨ k < e.card → ∀ a, ¬forbidden e a

namespace ClassicalCSP
variable (F : ClassicalCSP V k d)

/-- Coordinate subspace spanned by the allowed basis tuples. Its orthogonal
complement is the range of the diagonal matrix with ones on forbidden tuples. -/
def kernel (e : Finset V) : Submodule ℂ (Ket e d) where
  carrier := {v | ∀ a, F.forbidden e a → v a = 0}
  zero_mem' := by simp
  add_mem' := by intro v w hv hw a ha; change v a + w a = 0; rw [hv a ha, hw a ha, add_zero]
  smul_mem' := by intro c v hv a ha; change c * v a = 0; rw [hv a ha, mul_zero]

def diagonal : Instance V k d where
  forbidden e := (F.kernel e)ᗮ
  absent e he := by
    have ht : F.kernel e = ⊤ := eq_top_iff.mpr (fun _ _ a ha => False.elim (F.absent e he a ha))
    simp [ht]

theorem diagonal_passes (e : Finset V) (z : Assignment V d) :
    F.diagonal.Passes z e ↔ ∀ a, F.forbidden e a → ∏ i : e, (z i).val (a i) = 0 := by
  rw [Instance.passes_iff]
  change _ ∈ (F.kernel e)ᗮᗮ ↔ _
  rw [Submodule.orthogonal_orthogonal]
  rfl

def basisState (a : Fin d) : State d :=
  ⟨Pi.single a 1, fun h => by simpa using congrFun h a⟩

theorem basis_passes (e : Finset V) (a : V → Fin d) :
    F.diagonal.Passes (fun i => basisState (a i)) e ↔ ¬F.forbidden e (fun i => a i) := by
  classical
  rw [diagonal_passes]
  constructor
  · intro h hf
    simpa [basisState] using h _ hf
  · intro ha b hb
    by_contra hn
    have hcoord : ∀ i : e, a i = b i := by
      intro i
      by_contra h
      exact hn (Finset.prod_eq_zero (mem_univ i) (by simp [basisState, Pi.single_eq_of_ne (Ne.symm h)]))
    exact ha ((funext hcoord).symm ▸ hb)

/-- Pick a nonzero coordinate at each vertex. A quantum solution rounds to
one classical labeling simultaneously on every support it passes. -/
theorem round (z : Assignment V d) : ∃ a : V → Fin d,
    ∀ e, F.diagonal.Passes z e → ¬F.forbidden e (fun i => a i) := by
  classical
  have hx (i : V) : ∃ a, (z i).val a ≠ 0 := by
    by_contra! h
    exact (z i).property (funext h)
  choose a ha using hx
  refine ⟨a, fun e h hf => ?_⟩
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i.val)) ((F.diagonal_passes e z).1 h _ hf)

/-- Includes every induced restriction and every deletion by taking the
corresponding predicate E on supports. -/
theorem equivalent_on (E : Finset V → Prop) :
    (∃ z, ∀ e, E e → F.diagonal.Passes z e) ↔
      ∃ a : V → Fin d, ∀ e, E e → ¬F.forbidden e (fun i => a i) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨a, ha⟩ := F.round z
    exact ⟨a, fun e he => ha e (hz e he)⟩
  · rintro ⟨a, ha⟩
    exact ⟨fun v => basisState (a v), fun e he => (F.basis_passes e a).2 (ha e he)⟩

theorem accepts_iff (C : Finset V) :
    F.diagonal.Accepts C ↔ ∃ a : V → Fin d, ∀ e ⊆ C, ¬F.forbidden e (fun i => a i) :=
  F.equivalent_on (fun e => e ⊆ C)

theorem same_deletion_distance (hd : 0 < d) :
    IsLeast {j : ℕ | ∃ R : Finset (Finset V), R.card = j ∧
      ∃ a : V → Fin d, ∀ e, e ∉ R → ¬F.forbidden e (fun i => a i)} F.diagonal.distance := by
  have h := F.diagonal.deletion_minimum hd
  simpa only [F.equivalent_on] using h

end ClassicalCSP
end
end QSat

