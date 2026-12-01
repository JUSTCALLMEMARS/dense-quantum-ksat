import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Finite relative entropy and binary correction costs (§2.3) -/

namespace QSat
open Finset Real
noncomputable section

structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law
variable {Ω : Type*} [Fintype Ω]

def mean (P : Law Ω) (g : Ω → ℝ) : ℝ := ∑ x, P.mass x * g x

def entropy (P : Law Ω) : ℝ := -P.mean (fun x => log (P.mass x))

def relativeEntropy (P Q : Law Ω) : WithTop ℝ := by
  classical
  exact if ∀ x, 0 < P.mass x → 0 < Q.mass x then
    ↑(P.mean fun x => log (P.mass x / Q.mass x)) else ⊤

/-- Lemma 2. Missing mass under Q gives infinite relative entropy. -/
theorem lemma2 (P Q : Law Ω) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x, 0 < P.mass x → 0 < f x) (hZ : 0 < Q.mean f) :
    ((P.mean (fun x => log (f x)) - log (Q.mean f) : ℝ) : WithTop ℝ) ≤ P.relativeEntropy Q := by
  classical
  unfold relativeEntropy
  split_ifs with hdom
  · apply WithTop.coe_le_coe.mpr
    let Z := Q.mean f
    have step (x : Ω) :
        P.mass x * log (f x) - P.mass x * log Z - P.mass x * log (P.mass x / Q.mass x) ≤
          Q.mass x * f x / Z - P.mass x := by
      by_cases hp : 0 < P.mass x
      · have hq := hdom x hp
        have hfx := hs x hp
        have hz : 0 < Z := hZ
        have ht := Real.log_le_sub_one_of_pos (show 0 < (Q.mass x * f x / Z) / P.mass x by positivity)
        rw [Real.log_div (by positivity) hp.ne', Real.log_div (by positivity) hz.ne',
          Real.log_mul hq.ne' hfx.ne'] at ht
        have hh := mul_le_mul_of_nonneg_left ht hp.le
        rw [Real.log_div hp.ne' hq.ne']
        have he : P.mass x * ((Q.mass x * f x / Z) / P.mass x - 1) =
            Q.mass x * f x / Z - P.mass x := by field_simp
        rw [he] at hh
        linarith
      · have hx := le_antisymm (le_of_not_gt hp) (P.nonneg x)
        simp [hx]
        exact div_nonneg (mul_nonneg (Q.nonneg x) (hf x)) hZ.le
    have h := sum_le_sum (s := univ) (fun x _ => step x)
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, P.total, one_mul] at h
    change P.mean (fun x => log (f x)) - log Z - P.mean (fun x => log (P.mass x / Q.mass x)) ≤
      Z / Z - 1 at h
    rw [div_self hZ.ne', sub_self] at h
    linarith
  · exact le_top

/-- Gibbs' inequality for non-normalized positive reference weights. -/
theorem entropy_le_log_partition (P : Law Ω) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsupp : ∀ x, 0 < P.mass x → 0 < w x)
    (hZ : 0 < ∑ x, w x) :
    P.entropy ≤ log (∑ x, w x) - P.mean (fun x => log (w x)) := by
  let Z := ∑ x, w x
  have hsingle (x : Ω) : P.mass x * (log (w x) - log Z - log (P.mass x)) ≤ w x / Z - P.mass x := by
    by_cases hp : 0 < P.mass x
    · have hwpos := hsupp x hp
      have hh := Real.log_le_sub_one_of_pos (show 0 < w x / Z / P.mass x from
          div_pos (div_pos hwpos hZ) hp)
      rw [Real.log_div (div_pos hwpos hZ).ne' hp.ne', Real.log_div hwpos.ne' hZ.ne'] at hh
      have he : P.mass x * (w x / Z / P.mass x - 1) = w x / Z - P.mass x := by field_simp
      exact (mul_le_mul_of_nonneg_left hh hp.le).trans_eq he
    · have h0 := le_antisymm (le_of_not_gt hp) (P.nonneg x)
      simpa only [h0, zero_mul, sub_zero] using (div_nonneg (hw x) hZ.le)
  have h := sum_le_sum (s := univ) (fun x _ => hsingle x)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul, ← Finset.sum_div] at h
  change P.mean (fun x => log (w x)) - log Z - P.mean (fun x => log (P.mass x)) ≤ Z / Z - 1 at h
  rw [div_self hZ.ne', sub_self] at h
  unfold entropy
  linarith

end Law

def binaryEntropy (u : ℝ) : ℝ := -(u * log u + (1-u) * log (1-u))

theorem binary_correction {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (t : ℝ) :
    binaryEntropy u ≤ log (1 + exp (-t)) + t * u := by
  let P : Law Bool := ⟨fun b => if b then u else 1-u,
    fun b => by cases b <;> simp [hu, hu'], by simp⟩
  let w (b : Bool) := if b then exp (-t) else 1
  have h := P.entropy_le_log_partition w (fun b => by cases b <;> simp [w, exp_nonneg])
    (fun b _ => by cases b <;> simp [w, exp_pos])
    (by simp [w]; positivity)
  simpa [Law.entropy, Law.mean, P, w, Fintype.sum_bool, binaryEntropy, add_comm, mul_comm] using h

theorem binary_correction_five {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    binaryEntropy u ≤ 0.01 + 5 * u := by
  apply (binary_correction hu hu' 5).trans
  have he : (100 : ℝ) ≤ exp 5 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show (2.7 : ℝ) ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 5
    rw [← exp_nat_mul] at hh
    norm_num at hh ⊢
    linarith
  have hneg : exp (-5) ≤ 0.01 := by rw [exp_neg]; exact (inv_le_comm₀ (exp_pos _) (by norm_num)).mpr (by norm_num; linarith)
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + exp (-5) by positivity)]

end
end QSat

