import QSat.Ordered
import QSat.Unary
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.Lattice

/-! # The finite optimization problem and its one-site losses (§5.1, §5.3) -/
namespace QSat
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {s d : ℕ}

/-- Probability-weighted loss on ordered tuples, with independently sampled slots. -/
def populationLoss {k : ℕ} (Φ : Instance V k d) (P : V → ℝ) (z : Assignment V d) : ℝ :=
  ∑ x : Fin k → V, (∏ i, P (x i)) * orderedLoss Φ z x

/-- Conditional loss with the first vertex fixed and the other slots sampled independently. -/
def siteLoss (Φ : Instance V (s+1) d) (P : V → ℝ) (z : Assignment V d) (a : V) : ℝ :=
  ∑ y : Fin s → V, (∏ j, P (y j)) * orderedLoss Φ z (Fin.cons a y)

omit [Fintype V] in
private theorem support_insert (i : Fin (s+1)) (a : V) (y : Fin s → V) :
    orderedSupport (i.insertNth a y) = insert a (univ.image y) := by
  ext v
  simp only [orderedSupport, mem_image, mem_univ, true_and, mem_insert]
  exact Set.ext_iff.mp (Fin.range_insertNth i a y) v

private theorem loss_insert (Φ : Instance V (s+1) d) (z : Assignment V d)
    (i : Fin (s+1)) (a : V) (y : Fin s → V) :
    orderedLoss Φ z (i.insertNth a y) = orderedLoss Φ z (Fin.cons a y) := by
  classical
  rw [← Fin.insertNth_zero' a y]
  exact congrArg (fun e : Finset V => if e.card = s+1 ∧ ¬Φ.Passes z e then (1:ℝ) else 0)
    ((support_insert i a y).trans (support_insert 0 a y).symm)

private theorem prod_erase_slot (i : Fin (s+1)) (f : Fin (s+1) → ℝ) :
    ∏ j ∈ univ.erase i, f j = ∏ h, f (i.succAbove h) := by
  have he : univ.erase i = univ.map i.succAboveEmb := by
    ext j
    simp [ne_comm]
  rw [he, prod_map]
  rfl

/-- Group one slot first. The right-hand side is independent of its index. -/
theorem slot_group (Φ : Instance V (s+1) d) (P Q : V → ℝ) (z : Assignment V d)
    (i : Fin (s+1)) :
    (∑ x : Fin (s+1) → V, Q (x i) * (∏ j ∈ univ.erase i, P (x j)) * orderedLoss Φ z x) =
      ∑ a, Q a * siteLoss Φ P z a := by
  classical
  let e := Fin.insertNthEquiv (fun _ : Fin (s+1) => V) i
  rw [← e.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [siteLoss, mul_sum]
  apply sum_congr rfl
  intro y _
  change Q (i.insertNth (α := fun _ => V) a y i) * (∏ j ∈ univ.erase i, P (i.insertNth (α := fun _ => V) a y j)) *
    orderedLoss Φ z (i.insertNth a y) = _
  rw [Fin.insertNth_apply_same, prod_erase_slot, loss_insert]
  simp [mul_assoc]

theorem population_eq_sites (Φ : Instance V (s+1) d) (P : V → ℝ) (z : Assignment V d) :
    populationLoss Φ P z = ∑ a, P a * siteLoss Φ P z a := by
  rw [← slot_group Φ P P z 0]
  unfold populationLoss
  apply sum_congr rfl
  intro x _
  rw [mul_prod_erase _ (fun j => P (x j)) (mem_univ (0 : Fin (s+1)))]

theorem site_nonneg (Φ : Instance V (s+1) d) {P : V → ℝ} (h : ∀ a, 0 ≤ P a)
    (z : Assignment V d) (a : V) : 0 ≤ siteLoss Φ P z a :=
  sum_nonneg fun y _ => mul_nonneg (prod_nonneg (fun i _ => h _))
    (by unfold orderedLoss; split <;> norm_num)

/-- Changing one ray affects precisely the tuples in which that vertex occurs once. -/
theorem single_site_change (Φ : Instance V (s+1) d) (P : V → ℝ) (z : Assignment V d)
    (a : V) (u : State d) :
    populationLoss Φ P (Function.update z a u) - populationLoss Φ P z =
      (s+1 : ℕ) * P a * (siteLoss Φ P (Function.update z a u) a - siteLoss Φ P z a) := by
  classical
  let w := Function.update z a u
  let D (x : Fin (s+1) → V) := orderedLoss Φ w x - orderedLoss Φ z x
  let Q (v : V) := if v = a then P v else 0
  have count (x : Fin (s+1) → V) :
      (∏ j, P (x j)) * D x =
        ∑ i, Q (x i) * (∏ j ∈ univ.erase i, P (x j)) * D x := by
    by_cases hi : Function.Injective x
    · by_cases ha : ∃ i, x i = a
      · obtain ⟨i,hi'⟩ := ha
        rw [sum_eq_single i]
        · rw [show Q (x i) = P (x i) by simp [Q,hi'], mul_prod_erase _ (fun j => P (x j)) (mem_univ i)]
        · intro j _ hj
          have h : x j ≠ a := fun h => hj (hi (h.trans hi'.symm))
          simp [Q, h]
        · simp
      · have he : ∀ v ∈ orderedSupport x, w v = z v := by
          intro v hv
          obtain ⟨i,_,rfl⟩ := mem_image.mp hv
          exact Function.update_of_ne (fun h => ha ⟨i,h⟩) ..
        have heq : D x = 0 := by
          simp only [D, orderedLoss, passes_congr Φ _ he, sub_self]
        simp [heq]
    · simp [D, orderedLoss_repeat _ _ hi]
  calc
    _ = ∑ x, (∏ j, P (x j)) * D x := by simp only [populationLoss,D,w,mul_sub,sum_sub_distrib]
    _ = ∑ i : Fin (s+1), ∑ x, Q (x i) * (∏ j ∈ univ.erase i, P (x j)) * D x := by
      simp_rw [count]; rw [sum_comm]
    _ = ∑ _i : Fin (s+1), P a * (siteLoss Φ P w a - siteLoss Φ P z a) := by
      apply sum_congr rfl
      intro i _
      simp only [D,mul_sub,sum_sub_distrib,slot_group]
      simp [Q,ite_mul]
    _ = _ := by simp [w]; ring

theorem best_site_of_minimum (Φ : Instance V (s+1) d) {P : V → ℝ} {z : Assignment V d}
    (hz : ∀ w, populationLoss Φ P z ≤ populationLoss Φ P w) (a : V) (ha : 0 < P a)
    (u : State d) : siteLoss Φ P z a ≤ siteLoss Φ P (Function.update z a u) a := by
  have h := sub_nonneg.mpr (hz (Function.update z a u))
  rw [single_site_change] at h
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity)).mp h)

/-- The polynomial for a fixed assignment along the line joining S to μ. -/
def mixture (S μ : V → ℝ) (t : ℝ) (v : V) : ℝ := (1-t) * S v + t * μ v

theorem loss_derivative (Φ : Instance V (s+1) d) (S μ : V → ℝ) (z : Assignment V d) (t : ℝ) :
    HasDerivAt (fun r => populationLoss Φ (mixture S μ r) z)
      ((s+1 : ℕ) * ∑ a, (μ a-S a) * siteLoss Φ (mixture S μ t) z a) t := by
  classical
  have hm (a : V) : HasDerivAt (fun r => mixture S μ r a) (μ a-S a) t := by
    unfold mixture
    convert (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).mul_const (S a)).add
      ((hasDerivAt_id t).mul_const (μ a)) using 1 <;> first | rfl | ring
  have hx (x : Fin (s+1) → V) := (HasDerivAt.fun_finsetProd
    (u := univ) (fun j _ => hm (x j))).mul_const (orderedLoss Φ z x)
  apply (HasDerivAt.fun_sum (u := univ) (fun x _ => hx x)).congr_deriv
  simp only [smul_eq_mul, sum_mul]
  rw [sum_comm]
  simp_rw [show ∀ (x : Fin (s+1) → V) (i : Fin (s+1)),
    (∏ j ∈ univ.erase i, mixture S μ t (x j)) * (μ (x i)-S (x i)) * orderedLoss Φ z x =
    (μ (x i)-S (x i)) * (∏ j ∈ univ.erase i, mixture S μ t (x j)) * orderedLoss Φ z x
    from fun _ _ => by ring]
  simp_rw [slot_group Φ (mixture S μ t) (fun a => μ a - S a) z]
  simp

end
end QSat
