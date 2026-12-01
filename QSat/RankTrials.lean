import QSat.Paired
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.Ring.Pow

/-! # The rank process for one center (§§2.1, 4.5–4.6)

We track the common kernel of the rows. Its intersection with the kernel
of the next probe is exactly the kernel of the vertically stacked matrix. -/

namespace QSat
open Finset Module
noncomputable section

namespace Law
variable {Ω : Type*} [Fintype Ω]

theorem mean_const (P : Law Ω) (c : ℝ) : P.mean (fun _ => c) = c := by
  simp only [mean, ← Finset.sum_mul, P.total, one_mul]

theorem mean_mono (P : Law Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : P.mean f ≤ P.mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

theorem mean_add (P : Law Ω) (f g : Ω → ℝ) : P.mean (fun x => f x + g x) = P.mean f + P.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_mul (P : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    P.mean (fun x => c * f x) = c * P.mean f := by simp only [mean, mul_sum]; congr 1; ext; ring

end Law

namespace ProbeModel
variable {m d p D₀ r : ℕ} (M : ProbeModel m d p D₀ r) (w : Word m) (i : Fin m) (j : Bool)

def kernel (x : Fin r) : Submodule ℂ (Local d) where
  carrier := {v | ∀ row ∈ M.rows i j x, ∑ c, evalRow row c * v c = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v t hv ht row hr
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hv row hr, ht row hr, add_zero]
  smul_mem' := by
    intro c v hv row hr
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, hv row hr, mul_zero]
where
  evalRow (row : Fin d → MvPolynomial (Fin p) ℂ) (c : Fin d) : ℂ :=
    MvPolynomial.eval (M.feature x w) (row c)

theorem fails_iff (v : State d) (x : Fin r) :
    M.fails w i j v x ↔ v.val ∉ M.kernel w i j x := by
  classical
  change (∃ row ∈ _, _ ≠ 0) ↔ ¬∀ row ∈ _, _ = 0
  push Not
  rfl

open scoped Classical in
theorem loss_mean (v : State d) :
    M.loss w i j v = M.law.mean (fun x => if v.val ∉ M.kernel w i j x then 1 else 0) := by
  classical
  simp [loss, pattern, Law.mean, Finset.sum_filter, fails_iff, mul_ite]

end ProbeModel

namespace RankTrials
variable {d r : ℕ}
abbrev Space (d : ℕ) := Submodule ℂ (Local d)

variable (P : Law (Fin r)) (H : Fin r → Space d)

/-- Expectation after h independent intersections, starting with U. -/
def run (F : Space d → ℝ) : ℕ → Space d → ℝ
  | 0, U => F U
  | h+1, U => P.mean (fun x => run F h (U ⊓ H x))

theorem run_mono {F G : Space d → ℝ} (hf : ∀ U, F U ≤ G U) (h : ℕ) (U : Space d) :
    run P H F h U ≤ run P H G h U := by
  induction h generalizing U with
  | zero => exact hf U
  | succ h ih => exact P.mean_mono (fun _ => ih _)

theorem run_const (c : ℝ) (h : ℕ) (U : Space d) : run P H (fun _ => c) h U = c := by
  induction h generalizing U with
  | zero => rfl
  | succ h ih => simp only [run, ih, P.mean_const]

theorem run_scale (c : ℝ) (F : Space d → ℝ) (h : ℕ) (U : Space d) :
    run P H (fun U => c * F U) h U = c * run P H F h U := by
  induction h generalizing U with
  | zero => rfl
  | succ h ih => simp only [run, ih, P.mean_mul]

theorem run_add (F : Space d → ℝ) (h l : ℕ) (U : Space d) :
    run P H F (h+l) U = run P H (run P H F l) h U := by
  induction h generalizing U with
  | zero => simp [run]
  | succ h ih => simp only [Nat.succ_add,run,ih]

open scoped Classical in
def deficient (U : Space d) : ℝ := if U = ⊥ then 0 else 1

def q (h : ℕ) (U : Space d) := run P H deficient h U

@[simp] theorem q_bot (h : ℕ) : q P H h ⊥ = 0 := by
  classical
  induction h with
  | zero => simp [q, run, deficient]
  | succ h ih => change P.mean (fun x => q P H h (⊥ ⊓ H x)) = 0; simp [ih, Law.mean_const]

theorem q_bounds (h : ℕ) (U : Space d) : 0 ≤ q P H h U ∧ q P H h U ≤ 1 := by
  classical
  constructor
  · rw [← run_const P H 0 h U]
    exact run_mono P H (fun _ => by unfold deficient; split_ifs <;> norm_num) h U
  · rw [← run_const P H 1 h U]
    exact run_mono P H (fun _ => by unfold deficient; split_ifs <;> norm_num) h U

theorem q_space_mono (h : ℕ) {U W : Space d} (hUW : U ≤ W) : q P H h U ≤ q P H h W := by
  classical
  induction h generalizing U W with
  | zero =>
    change deficient U ≤ deficient W
    unfold deficient
    split_ifs <;> simp_all
  | succ h ih => exact P.mean_mono fun x => ih (inf_le_inf_right _ hUW)

theorem q_concat (h : ℕ) : q P H (h+h) ⊤ ≤ q P H h ⊤ ^ 2 := by
  classical
  have hle (U : Space d) : q P H h U ≤ q P H h ⊤ * deficient U := by
    by_cases hu : U = ⊥
    · simp [hu, deficient]
    · simpa [deficient, hu] using q_space_mono P H h (show U ≤ ⊤ from le_top)
  unfold q
  rw [run_add, pow_two]
  exact (run_mono P H hle h ⊤).trans_eq (run_scale P H _ _ h ⊤)

open scoped Classical in
def rayFailure (v : State d) : ℝ := P.mean fun x => if v.val ∉ H x then 1 else 0

/-- A best ray is lost by a single table with probability at most h b. -/
theorem union_bound (v : State d) (h : ℕ) {U : Space d} (hv : v.val ∈ U) :
    1 - q P H h U ≤ h * rayFailure P H v := by
  classical
  induction h generalizing U with
  | zero =>
    have hu : U ≠ ⊥ := fun he => v.property (by simpa [he] using hv)
    simp [q, run, deficient, hu]
  | succ h ih =>
    let b := rayFailure P H v
    have hb : 0 ≤ b := (P.mean_const 0).symm.le.trans
      (P.mean_mono (fun x => by split_ifs <;> norm_num))
    have hs (x : Fin r) : 1 ≤ q P H h (U ⊓ H x) +
        ((h:ℝ)*b + (if v.val ∉ H x then 1 else 0)) := by
      by_cases hx : v.val ∈ H x
      · have hh := ih (U := U ⊓ H x) ⟨hv,hx⟩
        simp [hx]
        linarith
      · simp [hx]
        linarith [((q_bounds P H h (U ⊓ H x)).1), mul_nonneg (Nat.cast_nonneg h) hb]
    have hh := P.mean_mono hs
    rw [P.mean_const, P.mean_add, P.mean_add, P.mean_const] at hh
    change 1 ≤ q P H (h+1) U + ((h:ℝ)*b+b) at hh
    change 1 - q P H (h+1) U ≤ ((h+1 : ℕ):ℝ)*b
    push_cast
    linarith

/-- A nonzero surviving subspace loses at least one dimension whenever the
next probe fails any fixed nonzero ray chosen inside it. -/
theorem rank_drift (b : ℝ) (hbest : ∀ v : State d, b ≤ rayFailure P H v)
    (U : Space d) (hu : U ≠ ⊥) :
    b + P.mean (fun x => (finrank ℂ (U ⊓ H x : Space d) : ℝ)) ≤ finrank ℂ U := by
  classical
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  let z : State d := ⟨v,hv0⟩
  have hs (x : Fin r) : (if v ∉ H x then (1:ℝ) else 0) +
      finrank ℂ (U ⊓ H x : Space d) ≤ finrank ℂ U := by
    by_cases hx : v ∈ H x
    · simpa [hx] using (show (finrank ℂ (U ⊓ H x : Space d) : ℝ) ≤ finrank ℂ U by
        exact_mod_cast Submodule.finrank_mono (inf_le_left : U ⊓ H x ≤ U))
    · have hlt : U ⊓ H x < U := lt_of_le_of_ne inf_le_left (fun he => hx ((he.ge hv).2))
      rw [if_pos hx]
      exact_mod_cast (show 1 + finrank ℂ (U ⊓ H x : Space d) ≤ finrank ℂ U by
        have := Submodule.finrank_lt_finrank_of_lt hlt; omega)
  have hh := P.mean_mono hs
  rw [P.mean_const, P.mean_add] at hh
  exact (add_le_add_left (hbest z) _).trans hh

/-- Finite-horizon form of the waiting-time argument on page 7:
h b Pr(the table is deficient) ≤ starting kernel dimension. -/
theorem waiting_bound {b : ℝ} (hb : 0 ≤ b) (hbest : ∀ v : State d, b ≤ rayFailure P H v)
    (h : ℕ) (U : Space d) : (h : ℝ) * b * q P H h U ≤ finrank ℂ U := by
  classical
  induction h generalizing U with
  | zero => simp
  | succ h ih =>
    by_cases hu : U = ⊥
    · simp [hu]
    have hs := P.mean_mono (fun x => ih (U ⊓ H x))
    rw [P.mean_mul] at hs
    change (h:ℝ)*b * q P H (h+1) U ≤ _ at hs
    have hdrift := rank_drift P H b hbest U hu
    have hh := mul_le_mul_of_nonneg_left (q_bounds P H (h+1) U).2 hb
    push_cast
    linarith

end RankTrials
end
end QSat

