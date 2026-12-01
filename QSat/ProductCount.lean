import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic

/-! Counting a relation involving two different coordinates of a uniform
Cartesian product, as used in the union bound of Proposition 6. -/

namespace QSat
open Finset
noncomputable section

theorem two_coordinate_count {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → Type*) [∀ i, Fintype (A i)] {i j : I} (hij : i ≠ j)
    (P : A i → A j → Prop) [DecidableRel P] (b : ℕ)
    (hP : ∀ x, (univ.filter (P x)).card ≤ b) :
    ((univ : Finset (∀ l, A l)).filter fun t => P (t i) (t j)).card * Fintype.card (A j) ≤
      b * Fintype.card (∀ l, A l) := by
  classical
  let Rest := (l : {l : I // l ≠ j}) → A l.val
  let e := Equiv.piSplitAt j A
  have htotal : Fintype.card (∀ l, A l) = Fintype.card (A j) * Fintype.card Rest :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have hcount : ((univ : Finset (∀ l, A l)).filter fun t => P (t i) (t j)).card ≤
      Fintype.card Rest * b := by
    calc
      _ = ∑ t : (∀ l, A l), if P (t i) (t j) then 1 else 0 := Finset.card_filter _ _
      _ = ∑ v : A j × Rest, if P ((e.symm v) i) ((e.symm v) j) then 1 else 0 :=
        (e.symm.sum_comp (fun t => if P (t i) (t j) then 1 else (0 : ℕ))).symm
      _ = ∑ y : Rest, ∑ x : A j, if P (y ⟨i, hij⟩) x then 1 else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp [e, Equiv.piSplitAt, hij]
      _ ≤ ∑ _ : Rest, b := by
        apply sum_le_sum
        intro y _
        simpa only [← Finset.card_filter] using hP (y ⟨i, hij⟩)
      _ = _ := by simp
  rw [htotal]
  calc
    _ ≤ (Fintype.card Rest * b) * Fintype.card (A j) := Nat.mul_le_mul_right _ hcount
    _ = _ := by ring

end
end QSat

