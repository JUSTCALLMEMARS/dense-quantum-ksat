import QSat.Paired
import QSat.Ordered
import Mathlib.Algebra.BigOperators.Fin

/-! # Conditional rows of an orthogonal projector (§2.1, §5.2).
Rows are indexed by output basis coordinates. Keeping all matrix rows gives
the same kernel as taking a row-space basis, at every projector rank. -/
namespace QSat
open Finset MvPolynomial
open scoped Classical BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] {s d : ℕ}
namespace ConditionalRows

def vertex (x : Fin (s+1) → V) (i : Fin (s+1)) : orderedSupport x :=
  ⟨x i, mem_image_of_mem _ (mem_univ i)⟩

private def vertexEquiv (x : Fin (s+1) → V) (hx : Function.Injective x) :
    Fin (s+1) ≃ orderedSupport x := Equiv.ofBijective (vertex x)
  ⟨fun _ _ h => hx (congrArg Subtype.val h), by
    intro v
    obtain ⟨i,_,he⟩ := mem_image.mp v.2
    exact ⟨i,Subtype.ext he⟩⟩

def entry (Φ : Instance V (s+1) d) (x : Fin (s+1) → V) (β γ : orderedSupport x → Fin d) : ℂ :=
  Φ.projector _ (EuclideanSpace.basisFun _ ℂ β) γ

def row (Φ : Instance V (s+1) d) (x : Fin (s+1) → V) (coord : Fin s → Fin d → I)
    (γ : orderedSupport x → Fin d) (c : Fin d) : MvPolynomial I ℂ :=
  ∑ β : orderedSupport x → Fin d, if β (vertex x 0) = c then
    C (entry Φ x β γ) * ∏ j, X (coord j (β (vertex x j.succ))) else 0

theorem row_degree (Φ : Instance V (s+1) d) (x : Fin (s+1) → V) (coord : Fin s → Fin d → I)
    (γ : orderedSupport x → Fin d) (c : Fin d) : (row Φ x coord γ c).totalDegree ≤ s := by
  apply totalDegree_finsetSum_le
  intro β _
  split
  · apply (totalDegree_mul ..).trans
    simp only [totalDegree_C,zero_add]
    apply (totalDegree_finsetProd ..).trans
    simp
  · simp

private theorem projector_coordinate (Φ : Instance V (s+1) d) (x : Fin (s+1) → V)
    (v : Ket (orderedSupport x) d) (γ : orderedSupport x → Fin d) :
    Φ.projector _ v γ = ∑ β, entry Φ x β γ * v β := by
  let L := (EuclideanSpace.projₗ γ).comp (Φ.projector (orderedSupport x)).toLinearMap
  change L v = _
  have he := (EuclideanSpace.basisFun (orderedSupport x → Fin d) ℂ).sum_repr v
  rw [← he, map_sum]
  simp only [map_smul, EuclideanSpace.basisFun_repr, smul_eq_mul]
  apply sum_congr rfl
  intro β _
  change v β * entry Φ x β γ = entry Φ x β γ * (∑ i, v i • EuclideanSpace.basisFun _ ℂ i) β
  rw [show (∑ i, v i • EuclideanSpace.basisFun _ ℂ i) = v from he]
  ring

theorem row_eval (Φ : Instance V (s+1) d) (x : Fin (s+1) → V) (hx : Function.Injective x)
    (coord : Fin s → Fin d → I) (feature : I → ℂ) (z : Assignment V d)
    (hz : ∀ j c, feature (coord j c) = (z (x j.succ)).val c)
    (γ : orderedSupport x → Fin d) :
    ∑ c, eval feature (row Φ x coord γ c) * (z (x 0)).val c =
      Φ.projector _ (tensor fun v : orderedSupport x => (z v).val) γ := by
  rw [projector_coordinate]
  simp only [row, map_sum, apply_ite (eval feature), map_mul, eval_C, map_prod, eval_X, hz, map_zero,
    sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro β _
  simp only [sum_ite_eq, mem_univ, if_true]
  change _ = entry Φ x β γ * ∏ v : orderedSupport x, (z v).val (β v)
  rw [← (vertexEquiv x hx).prod_comp (fun v : orderedSupport x => (z v).val (β v)), Fin.prod_univ_succ]
  change _ = entry Φ x β γ * ((z (x 0)).val (β (vertex x 0)) *
    ∏ j : Fin s, (z (x j.succ)).val (β (vertex x j.succ)))
  ring

/-- Gate, one selector per external slot, and the coordinates of each external vector. -/
abbrev Features (s d : ℕ) := Option (Fin s × Option (Fin d))
abbrev featureCount (s d : ℕ) := Fintype.card (Features s d)

theorem featureCount_eq : featureCount s d = 1 + s * (d+1) := by
  simp [featureCount,Features,Nat.add_comm]

def encode := Fintype.equivFin (Features s d)
def gateVar (s d : ℕ) : Fin (featureCount s d) := encode (s := s) (d := d) none
def bitVar (d : ℕ) (j : Fin s) : Fin (featureCount s d) := encode (some (j,none))
def vectorVar (j : Fin s) (c : Fin d) : Fin (featureCount s d) := encode (some (j,some c))

def features (active : Prop) (bits : Fin s → Bool) (v : Fin s → State d) (i : Fin (featureCount s d)) : ℂ :=
  match encode.symm i with
  | none => if active then 1 else 0
  | some (j,none) => if bits j then 1 else 0
  | some (j,some c) => (v j).val c

def selector (σ : Fin s → Bool) : MvPolynomial (Fin (featureCount s d)) ℂ :=
  X (gateVar s d) * ∏ j, if σ j then X (bitVar d j) else 1-X (bitVar d j)

theorem selector_eval (active : Prop) (bits σ : Fin s → Bool) (v : Fin s → State d) :
    eval (features active bits v) (selector σ) = if active ∧ bits = σ then 1 else 0 := by
  classical
  have h (j : Fin s) :
      eval (features active bits v) (if σ j then X (bitVar d j) else 1-X (bitVar d j)) =
        if bits j = σ j then 1 else 0 := by
    cases hb : bits j <;> cases hs : σ j <;> simp [features,bitVar,encode,hb]
  simp only [selector,map_mul,map_prod,h, eval_X]
  have hg : features active bits v (gateVar s d) = if active then 1 else 0 := by
    simp [features,gateVar,encode]
  rw [hg]
  by_cases he : bits = σ
  · subst σ; simp
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp he
    rw [prod_eq_zero (mem_univ j) (if_neg hj)]
    simp [he]

theorem selector_degree (σ : Fin s → Bool) : (selector (d := d) σ).totalDegree ≤ 1+s := by
  apply (totalDegree_mul ..).trans
  apply Nat.add_le_add (by simp)
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ _j : Fin s, 1 := by
      apply sum_le_sum
      intro j _
      split
      · simp
      · exact (totalDegree_sub ..).trans (by simp)
    _ = _ := by simp

@[simp] theorem feature_vector (active : Prop) (bits : Fin s → Bool) (v : Fin s → State d)
    (j : Fin s) (c : Fin d) : features active bits v (vectorVar j c) = (v j).val c := by
  simp [features,vectorVar,encode]

end ConditionalRows
end
end QSat
