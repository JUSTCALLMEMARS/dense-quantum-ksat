import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # The dyadic two-sibling estimate (4.9)

Index j represents table length 2^j. A bounded scalar function accounts for
the three ranges on page 8. Its successive values telescope with weights
1, 1/2, 1/4, …, including the case of identically zero detection. -/
namespace QSat
namespace Dyadic
open Finset Real
noncomputable section

def K : ℕ := 10000
def detected (q : ℝ) := (1 - q) ^ K

private lemma exp_neg_five : exp (-5) < (1 / 100 : ℝ) := by
  rw [exp_neg, one_div, inv_lt_inv₀ (exp_pos _) (by norm_num)]
  have h := pow_lt_pow_left₀ (show (2.7 : ℝ) < exp 1 by linarith [Real.exp_one_gt_d9])
    (by norm_num : (0 : ℝ) ≤ 2.7) (by decide : (5 : ℕ) ≠ 0)
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith

private theorem bernoulli {q : ℝ} (h : q ≤ 1) :
    1 - 10000 * q ≤ detected q := by
  simpa only [detected, K, Nat.cast_ofNat, mul_neg, sub_eq_add_neg] using
    one_add_mul_le_pow (a := -q) (by linarith : -2 ≤ -q) K

private theorem high_next {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hxy : y ≤ x ^ 2)
    (hy' : y ≤ 1) (hp : 1 / 100 ≤ detected x) : (99 / 100 : ℝ) ≤ detected y := by
  have hsmall : x < 1 / 2000 := by
    by_contra! hn
    have he := pow_le_pow_left₀ (sub_nonneg.mpr hx') (show 1-x ≤ exp (-x) by
      linarith [Real.add_one_le_exp (-x)]) K
    rw [← exp_nat_mul] at he
    have hh : (K : ℝ) * -x ≤ -5 := by change 10000 * -x ≤ -5; linarith
    exact (not_lt_of_ge hp) ((he.trans (exp_le_exp.mpr hh)).trans_lt exp_neg_five)
  have hy : y ≤ (1 / 2000 : ℝ)^2 := hxy.trans (pow_le_pow_left₀ hx hsmall.le _)
  exact (show (99/100 : ℝ) ≤ 1 - 10000*y by linarith only [hy]).trans (bernoulli hy')

private theorem low_step {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy' : y ≤ 1)
    (hxy : y ≤ x ^ 2) (hp : detected y < 1 / 100) : 8 * detected x ≤ detected y := by
  have hymin : 0.00009 ≤ y := by linarith only [bernoulli hy', hp]
  have hxlow : (1 / 1000 : ℝ) ≤ x := by
    by_contra! h
    have := pow_le_pow_left₀ hx h.le 2
    nlinarith only [this, hymin, hxy]
  have hfactor : (8 : ℝ) ≤ (1+x) ^ K := by
    apply le_trans _ (one_add_mul_le_pow (a := x) (by linarith only [hx]) K)
    change 8 ≤ 1 + 10000 * x
    linarith only [hxlow]
  calc
    _ ≤ (1+x) ^ K * (1-x) ^ K := mul_le_mul_of_nonneg_right hfactor (pow_nonneg (sub_nonneg.mpr hx') _)
    _ = ((1+x)*(1-x)) ^ K := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith only [hxy]) _

private def credit (p : ℝ) : ℝ :=
  if p < 1/100 then p else if p < 99/100 then 1/20 else 2/5

private theorem credit_mem {p : ℝ} (hp : 0 ≤ p) : 0 ≤ credit p ∧ credit p ≤ 1 := by
  unfold credit
  split_ifs <;> constructor <;> linarith

private theorem local_bound {p r : ℝ} (hp : 0 ≤ p)
    (lo : r < 1/100 → 8*p ≤ r) (hi : 1/100 ≤ p → 99/100 ≤ r) :
    credit p - (1/2) * credit r ≤ p^2 - (3/4) * p := by
  by_cases h : p < 1/100
  · by_cases h' : r < 1/100
    · have hh := lo h'
      simp only [credit, if_pos h, if_pos h']
      nlinarith [sq_nonneg p]
    · simp only [credit, if_pos h, if_neg h']
      split_ifs <;> nlinarith [sq_nonneg p]
  · have hh := hi (le_of_not_gt h)
    have h₁ : ¬ r < 1/100 := by linarith
    simp only [credit, if_neg h, if_neg h₁, if_neg (not_lt_of_ge hh)]
    split_ifs <;> nlinarith [sq_nonneg (p-3/8), sq_nonneg (p-99/100)]

/-- Equation (4.9). q j is the probability of rank deficiency for one table
of length 2^j. Concatenation of independent halves gives the square bound. -/
theorem sibling_detection (q : ℕ → ℝ) (hq : ∀ j, 0 ≤ q j) (hq' : ∀ j, q j ≤ 1)
    (hconcat : ∀ j, q (j+1) ≤ (q j)^2) :
    (3/4 : ℝ) * (∑' j : ℕ, (1/2 : ℝ)^j * detected (q j)) ≤
      ∑' j : ℕ, (1/2 : ℝ)^j * (detected (q j))^2 := by
  let p (j : ℕ) := detected (q j)
  let w (j : ℕ) := (1/2 : ℝ)^j
  have hp (j) : 0 ≤ p j := pow_nonneg (sub_nonneg.mpr (hq' j)) _
  have hp' (j) : p j ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (hq' j)) (by linarith [hq j])
  have hs (f : ℕ → ℝ) (h₀ : ∀ j, 0 ≤ f j) (h₁ : ∀ j, f j ≤ 1) :
      Summable (fun j => w j * f j) := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (by dsimp [w]; positivity) (h₀ j)) _
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    exact fun j => mul_le_of_le_one_right (by dsimp [w]; positivity) (h₁ j)
  have sp := hs p hp hp'
  have ss := hs (fun j => (p j)^2) (fun j => sq_nonneg _) (fun j => pow_le_one₀ (hp j) (hp' j))
  let v (j : ℕ) := w j * credit (p j)
  have sv : Summable v := hs _ (fun j => (credit_mem (hp j)).1) (fun j => (credit_mem (hp j)).2)
  have sv' : Summable (fun j => v (j+1)) := (summable_nat_add_iff 1).mpr sv
  have h0 : v 0 + (∑' j : ℕ, v (j+1)) = ∑' j : ℕ, v j := by
    simpa only [sum_range_one] using sv.sum_add_tsum_nat_add 1
  have h (j : ℕ) : v j - v (j+1) ≤ w j * (p j)^2 - (3/4) * (w j * p j) := by
    have hh := mul_le_mul_of_nonneg_left (local_bound (hp j)
      (low_step (hq j) (hq' j) (hq' (j+1)) (hconcat j))
      (high_next (hq j) (hq' j) (hconcat j) (hq' (j+1))))
      (show 0 ≤ w j by dsimp [w]; positivity)
    change w j * (credit (p j) - 1/2 * credit (p (j+1))) ≤ w j * (p j ^ 2 - 3/4 * p j) at hh
    have hw : w (j+1) = w j * (1/2) := pow_succ _ _
    dsimp only [v]
    rw [hw]
    linarith
  have hsum := (sv.sub sv').tsum_le_tsum h (ss.sub (sp.mul_left (3/4)))
  rw [sv.tsum_sub sv', ss.tsum_sub (sp.mul_left (3/4)), tsum_mul_left] at hsum
  have hv0 : 0 ≤ v 0 := mul_nonneg (by dsimp [w]; norm_num) (credit_mem (hp 0)).1
  change (3/4) * (∑' j, w j * p j) ≤ ∑' j, w j * p j ^ 2
  linarith

end
end Dyadic
end QSat

