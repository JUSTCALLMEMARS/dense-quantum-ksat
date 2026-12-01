import QSat.Model
import QSat.Entropy
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Expect

/-! # The experiment of Theorem 3 (§3.1)

A probe identity is drawn from one fixed finite law. Its feature vector
may depend on the entire hidden word and is shared by every center. -/

namespace QSat
open Finset MvPolynomial
open scoped BigOperators
noncomputable section

abbrev Word (m : ℕ) := Fin m → Bool

structure ProbeModel (m d p D₀ r : ℕ) where
  law : Law (Fin r)
  feature : Fin r → Word m → Fin p → ℂ
  rows : Fin m → Bool → Fin r → List (Fin d → MvPolynomial (Fin p) ℂ)
  degree_le : ∀ i j x row, row ∈ rows i j x → ∀ c, (row c).totalDegree ≤ D₀

namespace ProbeModel
variable {m d p D₀ r : ℕ} (M : ProbeModel m d p D₀ r)

def fails (w : Word m) (i : Fin m) (j : Bool) (v : State d) (x : Fin r) : Prop :=
  ∃ row ∈ M.rows i j x, ∑ c, eval (M.feature x w) (row c) * v.val c ≠ 0

open scoped Classical in
def pattern (w : Word m) (i : Fin m) (j : Bool) (v : State d) : Finset (Fin r) :=
  univ.filter (M.fails w i j v)

def loss (w : Word m) (i : Fin m) (j : Bool) (v : State d) : ℝ :=
  ∑ x ∈ M.pattern w i j v, M.law.mass x

def best (w : Word m) (i : Fin m) (j : Bool) : ℝ :=
  sInf (Set.range (M.loss w i j))

theorem best_is_minimum (hd : 0 < d) (w : Word m) (i : Fin m) (j : Bool) :
    IsLeast (Set.range (M.loss w i j)) (M.best w i j) := by
  classical
  let T := univ.filter (fun s : Finset (Fin r) => ∃ v, M.pattern w i j v = s)
  have hT : T.Nonempty := ⟨_, mem_filter.mpr ⟨mem_univ _, standardState hd, rfl⟩⟩
  obtain ⟨s, hs, hmin⟩ := T.exists_min_image (fun s => ∑ x ∈ s, M.law.mass x) hT
  obtain ⟨v, rfl⟩ := (mem_filter.mp hs).2
  have hl : IsLeast (Set.range (M.loss w i j)) (M.loss w i j v) := by
    refine ⟨⟨v, rfl⟩, ?_⟩
    rintro _ ⟨v', rfl⟩
    exact hmin _ (mem_filter.mpr ⟨mem_univ _, v', rfl⟩)
  unfold best
  rw [hl.csInf_eq]
  exact hl

theorem best_mem_unit (hd : 0 < d) (w : Word m) (i : Fin m) (j : Bool) :
    0 ≤ M.best w i j ∧ M.best w i j ≤ 1 := by
  obtain ⟨v, hv⟩ := (M.best_is_minimum hd w i j).1
  rw [← hv]
  constructor
  · exact sum_nonneg (fun x _ => M.law.nonneg x)
  · rw [← M.law.total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => M.law.nonneg x)

end ProbeModel

/-- Theorem 3 as stated in (3.1). The same C must work for every word length,
number of identities, law, feature map and family of polynomial rows. -/
def PairedComparison (d D₀ p : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (m r : ℕ) (M : ProbeModel m d p D₀ r),
    (𝔼 w : Word m, ∑ i, M.best w i (!(w i))) ≤
      C * (1 + 𝔼 w : Word m, ∑ i, M.best w i (w i))

end
end QSat

