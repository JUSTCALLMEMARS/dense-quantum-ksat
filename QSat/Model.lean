import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Product-state satisfiability and the canonical sampler (paper §1)

A tensor coordinate is indexed by one basis label for each vertex of the
unordered support. The forbidden subspace specifies an actual orthogonal
projection, including the zero projection on absent supports. -/

namespace QSat

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k d : ℕ}

abbrev Local (d : ℕ) := Fin d → ℂ
abbrev State (d : ℕ) := {u : Local d // u ≠ 0}
abbrev Assignment (V : Type*) (d : ℕ) := V → State d
abbrev Ket (ι : Type*) (d : ℕ) := EuclideanSpace ℂ (ι → Fin d)

def standardState (hd : 0 < d) : State d :=
  ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, hd⟩)⟩

def tensor {ι : Type*} [Fintype ι] (u : ι → Local d) : Ket ι d :=
  WithLp.toLp 2 fun a => ∏ i, u i (a i)

theorem tensor_ne_zero {ι : Type*} [Fintype ι] (u : ι → State d) :
    tensor (fun i => (u i).val) ≠ 0 := by
  classical
  have h (i : ι) : ∃ j, (u i).val j ≠ 0 := by
    by_contra! hz
    exact (u i).property (funext hz)
  choose a ha using h
  intro hz
  have he := congrArg (fun v : Ket ι d => v a) hz
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)) he

theorem tensor_inner {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → Local d) :
    inner ℂ (tensor u) (tensor v) = ∏ i, ∑ a, v i a * star (u i a) := by
  classical
  simp only [tensor, EuclideanSpace.inner_toLp_toLp, Fintype.prod_sum]
  simp only [dotProduct, Pi.star_apply, star_prod, Finset.prod_mul_distrib]

structure Instance (V : Type*) [Fintype V] [DecidableEq V] (k d : ℕ) where
  forbidden : (e : Finset V) → Submodule ℂ (Ket e d)
  absent : ∀ e, e = ∅ ∨ k < e.card → forbidden e = ⊥

namespace Instance

def projector (Φ : Instance V k d) (e : Finset V) := (Φ.forbidden e).starProjection

theorem projector_is_orthogonal (Φ : Instance V k d) (e : Finset V) :
    (Φ.projector e).toLinearMap.IsSymmetricProjection :=
  Submodule.isSymmetricProjection_starProjection _

/-- Any self-adjoint idempotent is precisely the projector onto its range. -/
theorem projector_of_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Ket ι d →ₗ[ℂ] Ket ι d) (hP : P.IsSymmetricProjection) :
    P = (LinearMap.range P).starProjection :=
  (P.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hP).choose_spec

def Passes (Φ : Instance V k d) (z : Assignment V d) (e : Finset V) : Prop :=
  Φ.projector e (tensor fun i : e => (z i).val) = 0

theorem passes_iff (Φ : Instance V k d) (z : Assignment V d) (e : Finset V) :
    Φ.Passes z e ↔ tensor (fun i : e => (z i).val) ∈ (Φ.forbidden e)ᗮ :=
  Submodule.starProjection_apply_eq_zero_iff _

theorem passes_of_bot {Φ : Instance V k d} {e : Finset V} (h : Φ.forbidden e = ⊥)
    (z : Assignment V d) : Φ.Passes z e := by simp [passes_iff, h]

def violations (Φ : Instance V k d) (z : Assignment V d) : Finset (Finset V) := by
  classical exact univ.filter (fun e => ¬Φ.Passes z e)

@[simp] theorem mem_violations {Φ : Instance V k d} {z : Assignment V d} {e : Finset V} :
    e ∈ Φ.violations z ↔ ¬Φ.Passes z e := by classical simp [violations]

def distance (Φ : Instance V k d) : ℕ :=
  sInf (Set.range fun z : Assignment V d => (Φ.violations z).card)

theorem distance_le (Φ : Instance V k d) (z : Assignment V d) :
    Φ.distance ≤ (Φ.violations z).card := Nat.sInf_le ⟨z, rfl⟩

theorem distance_attained (Φ : Instance V k d) (hd : 0 < d) :
    ∃ z : Assignment V d, (Φ.violations z).card = Φ.distance :=
  Nat.sInf_mem (s := Set.range fun z : Assignment V d => (Φ.violations z).card)
    ⟨_, (fun _ => standardState hd), rfl⟩

/-- Deleting the members of R permits exactly those assignments whose
violated supports are contained in R. -/
theorem deletion_iff (Φ : Instance V k d) (R : Finset (Finset V)) :
    (∃ z, ∀ e, e ∉ R → Φ.Passes z e) ↔ ∃ z, Φ.violations z ⊆ R := by
  classical
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, fun e he => by_contra (fun h => (mem_violations.mp he) (hz e h))⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, fun e he => by_contra (fun h => he (hz (mem_violations.mpr h)))⟩

theorem deletion_minimum (Φ : Instance V k d) (hd : 0 < d) :
    IsLeast {j : ℕ | ∃ R : Finset (Finset V), R.card = j ∧ ∃ z, ∀ e, e ∉ R → Φ.Passes z e}
      Φ.distance := by
  obtain ⟨z, hz⟩ := Φ.distance_attained hd
  refine ⟨⟨Φ.violations z, hz, (Φ.deletion_iff _).2 ⟨z, fun _ h => h⟩⟩, ?_⟩
  rintro j ⟨R, rfl, h⟩
  obtain ⟨w, hw⟩ := (Φ.deletion_iff R).1 h
  exact (Φ.distance_le w).trans (Finset.card_le_card hw)

def Far (Φ : Instance V k d) (ε : ℝ) : Prop :=
  ε * (Fintype.card V : ℝ) ^ k ≤ Φ.distance

/-- Values outside C can be set arbitrarily since d is positive. -/
def Accepts (Φ : Instance V k d) (C : Finset V) : Prop :=
  ∃ z : Assignment V d, ∀ e ⊆ C, Φ.Passes z e

theorem accepts_iff_local (Φ : Instance V k d) (C : Finset V) (hd : 0 < d) :
    Φ.Accepts C ↔ ∃ u : C → State d, ∀ (e : Finset V) (h : e ⊆ C),
      Φ.projector e (tensor fun i : e => (u ⟨i, h i.property⟩).val) = 0 := by
  classical
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨fun i => z i, hz⟩
  · rintro ⟨u, hu⟩
    refine ⟨fun a => if h : a ∈ C then u ⟨a, h⟩ else standardState hd, ?_⟩
    intro e h
    simpa [Passes, fun i : e => h i.property] using hu e h

theorem accepts_mono {Φ : Instance V k d} {C T : Finset V} (h : C ⊆ T) :
    Φ.Accepts T → Φ.Accepts C := fun ⟨z, hz⟩ => ⟨z, fun e he => hz e (he.trans h)⟩

theorem full_accepts_iff (Φ : Instance V k d) (hd : 0 < d) :
    Φ.Accepts univ ↔ Φ.distance = 0 := by
  classical
  constructor
  · rintro ⟨z, hz⟩
    have he : Φ.violations z = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e
      simpa using hz e (subset_univ e)
    simpa [he] using Φ.distance_le z
  · intro h
    obtain ⟨z, hz⟩ := Φ.distance_attained hd
    have he : Φ.violations z = ∅ := Finset.card_eq_zero.mp (hz.trans h)
    refine ⟨z, fun e _ => by_contra fun h' => ?_⟩
    have := mem_violations.mpr h'
    simp [he] at this

def samples (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) : Finset (Finset V) :=
  (univ : Finset V).powersetCard q

@[simp] theorem mem_samples {q : ℕ} {C : Finset V} : C ∈ samples V q ↔ C.card = q := by
  simp [samples]

@[simp] theorem card_samples (q : ℕ) : (samples V q).card = (Fintype.card V).choose q := by
  simp [samples]

def rejectProb (Φ : Instance V k d) (q : ℕ) : ℝ := by
  classical exact ((samples V q).filter (fun C => ¬Φ.Accepts C)).card / ((samples V q).card : ℝ)

theorem perfect_completeness (Φ : Instance V k d) (h : Φ.Accepts univ) (q : ℕ) :
    Φ.rejectProb q = 0 := by
  classical
  have hC (C : Finset V) : Φ.Accepts C := accepts_mono (subset_univ C) h
  simp [rejectProb, hC]

theorem full_reject (Φ : Instance V k d) (hd : 0 < d) (h : 0 < Φ.distance) :
    Φ.rejectProb (Fintype.card V) = 1 := by
  classical
  have hu : ¬Φ.Accepts univ := fun ha => (Nat.ne_of_gt h) ((Φ.full_accepts_iff hd).mp ha)
  have hS : samples V (Fintype.card V) = {univ} := by
    ext C
    simp [Finset.card_eq_iff_eq_univ]
  simp [rejectProb, hS, Finset.filter_singleton, hu]

def OnlyRankOneProducts (Φ : Instance V k d) : Prop :=
  ∀ e, Φ.forbidden e ≠ ⊥ →
    e.card = k ∧ ∃ u : e → State d, Φ.forbidden e = ℂ ∙ tensor (fun i => (u i).val)

end Instance
end
end QSat

