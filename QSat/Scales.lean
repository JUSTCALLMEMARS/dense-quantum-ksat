import QSat.Dyadic
import QSat.RankTrials

/-! # Comparing the loss of one center with all dyadic tests (§4.5) -/

namespace QSat
open Finset
noncomputable section

namespace Dyadic

def mass (p : ℕ → ℝ) := ∑' j : ℕ, (1/2 : ℝ)^j * p j

theorem summable_mass {p : ℕ → ℝ} (h₀ : ∀ j, 0 ≤ p j) (h₁ : ∀ j, p j ≤ 1) :
    Summable fun j : ℕ => (1/2 : ℝ)^j * p j :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (h₀ j))
    (fun j => mul_le_of_le_one_right (by positivity) (h₁ j)) summable_geometric_two

private theorem first_scale {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    ∃ s : ℕ, a ≤ 2^s*b ∧ 2^s*b ≤ 2*a ∧ ∀ j < s, 2^j*b < a := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (a / b) (by norm_num : (1:ℝ) < 2)
  have hex : ∃ n : ℕ, a ≤ 2^n*b := ⟨N, ((div_lt_iff₀ hb).mp hN).le⟩
  let s := Nat.find hex
  have hmin (j) (hj : j < s) : 2^j*b < a := lt_of_not_ge (Nat.find_min hex hj)
  refine ⟨s, Nat.find_spec hex, ?_, hmin⟩
  cases hs : s with
  | zero => simp; linarith
  | succ j =>
    have ht := hmin j (by omega)
    rw [pow_succ]
    linarith

/-- Equation (4.7) from the independent-table union bound. -/
theorem mass_upper {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (p : ℕ → ℝ)
    (h₀ : ∀ j, 0 ≤ p j) (h₁ : ∀ j, p j ≤ 1) (hK : ∀ j, p j ≤ (2^j*b)^K) :
    mass p ≤ 4*b := by
  by_cases h : b = 0
  · have hz (j) : p j = 0 := le_antisymm (by simpa [h,K] using hK j) (h₀ j)
    simp [mass,hz,h]
  have hpos := lt_of_le_of_ne hb (Ne.symm h)
  obtain ⟨s,hs,hs',hsmall⟩ := first_scale hpos hb'
  have hp (j) (hj : j < s) : p j ≤ (2^j*b)^2 := (hK j).trans
    (pow_le_pow_of_le_one (by positivity) (hsmall j hj).le (by decide : 2 ≤ K))
  have hpre : ∑ j ∈ range s, (1/2 : ℝ)^j*p j ≤ 2^s*b^2 := by
    calc
      _ ≤ ∑ j ∈ range s, 2^j*b^2 := by
        refine sum_le_sum (fun j hj => ?_)
        apply (mul_le_mul_of_nonneg_left (hp j (mem_range.mp hj)) (by positivity : 0 ≤ (1/2 : ℝ)^j)).trans_eq
        rw [one_div, inv_pow]
        field_simp
      _ = (∑ j ∈ range s, (2:ℝ)^j)*b^2 := (sum_mul ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hh := geom_sum_mul (2:ℝ) s
        norm_num at hh
        linarith
  have htail : (∑' j : ℕ, (1/2 : ℝ)^(j+s)*p (j+s)) ≤ (1/2 : ℝ)^s * 2 := by
    have ha := (summable_nat_add_iff s).mpr (summable_mass h₀ h₁)
    have hh := ha.tsum_le_tsum (g := fun j => (1/2 : ℝ)^s * (1/2 : ℝ)^j)
      (fun j => by
        change (1/2 : ℝ)^(j+s)*p (j+s) ≤ _
        rw [pow_add, mul_comm ((1/2 : ℝ)^j)]
        exact mul_le_of_le_one_right (by positivity) (h₁ _))
      (summable_geometric_two.mul_left _)
    simpa only [tsum_mul_left, tsum_geometric_two] using hh
  have hinv : (1/2 : ℝ)^s ≤ b := by
    rw [one_div, inv_pow, inv_le_comm₀ (by positivity) hpos]
    simpa only [one_div] using (div_le_iff₀ hpos).2 hs
  have hadd := (summable_mass h₀ h₁).sum_add_tsum_nat_add s
  unfold mass
  linarith [mul_le_mul_of_nonneg_right hs' hb]

/-- Equation (4.8) from the finite-horizon rank bound. -/
theorem mass_lower {b : ℝ} {d : ℕ} (hd : 0 < d) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (q : ℕ → ℝ) (h₀ : ∀ j, 0 ≤ q j) (h₁ : ∀ j, q j ≤ 1)
    (hwait : ∀ j, 2^j*b*q j ≤ d) :
    b / (8 * (K : ℝ) * d) ≤ mass (fun j => detected (q j)) := by
  let p (j) := detected (q j)
  have hp₀ (j) : 0 ≤ p j := pow_nonneg (sub_nonneg.mpr (h₁ _)) _
  have hp₁ (j) : p j ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (h₁ _)) (by linarith [h₀ j])
  by_cases h : b = 0
  · rw [h, zero_div]
    exact tsum_nonneg (fun j => mul_nonneg (by positivity) (hp₀ j))
  have hbpos := lt_of_le_of_ne hb (Ne.symm h)
  obtain ⟨s,hs,hs',_⟩ := first_scale (a := 2*K*(d:ℝ)) hbpos (by
    change b ≤ 2 * 10000 * (d:ℝ)
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith)
  have hq : (K:ℝ)*q s ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_right hs (h₀ s)
    have hh' := hwait s
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    apply le_of_mul_le_mul_right (a := (d:ℝ)) _ hd'
    linarith
  have hdet : 1/2 ≤ p s := by
    have hh := one_add_mul_le_pow (a := -(q s)) (by linarith [h₁ s] : -2 ≤ -q s) K
    change 1/2 ≤ (1-q s)^K
    rw [← sub_eq_add_neg] at hh
    linarith only [hh,hq]
  have hKpos : (0:ℝ) < K := by norm_num [K]
  calc
    _ ≤ (1/2 : ℝ)^s * (1/2) := by
      rw [one_div, inv_pow]
      field_simp
      linarith only [hs']
    _ ≤ (1/2 : ℝ)^s * p s := mul_le_mul_of_nonneg_left hdet (by positivity)
    _ ≤ _ := (summable_mass hp₀ hp₁).le_tsum s (fun j _ => mul_nonneg (by positivity) (hp₀ j))

end Dyadic

namespace ProbeModel
variable {m d p D₀ r : ℕ} (M : ProbeModel m d p D₀ r) (w : Word m) (i : Fin m) (j : Bool)

def deficiency (l : ℕ) := RankTrials.q M.law (M.kernel w i j) (2^l) ⊤
def detection (l : ℕ) := Dyadic.detected (M.deficiency w i j l)

/-- All three estimates, for the same loss and tables as in Theorem 3. -/
theorem detection_estimates (hd : 0 < d) :
    M.best w i j / (8 * (Dyadic.K : ℝ) * d) ≤ Dyadic.mass (M.detection w i j) ∧
    Dyadic.mass (M.detection w i j) ≤ 4 * M.best w i j ∧
    (3/4 : ℝ) * Dyadic.mass (M.detection w i j) ≤ Dyadic.mass (fun l => (M.detection w i j l)^2) := by
  classical
  let H := M.kernel w i j
  let b := M.best w i j
  let q := M.deficiency w i j
  have qb (l) := RankTrials.q_bounds M.law H (2^l) ⊤
  have hb := M.best_mem_unit hd w i j
  have hm := M.best_is_minimum hd w i j
  have hbest (z : State d) : b ≤ RankTrials.rayFailure M.law H z := by
    change b ≤ M.law.mean _
    rw [← M.loss_mean]
    exact hm.2 ⟨z,rfl⟩
  obtain ⟨z,hz⟩ := hm.1
  have hfail : RankTrials.rayFailure M.law H z = b := (M.loss_mean w i j z).symm.trans hz
  have hK (l) : M.detection w i j l ≤ (2^l*b)^Dyadic.K := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr (qb l).2)
    have hh := RankTrials.union_bound M.law H z (2^l) (U := ⊤) (by trivial)
    simpa only [hfail, Nat.cast_pow, Nat.cast_ofNat] using hh
  have hwait (l) : 2^l*b*q l ≤ d := by
    have hh := RankTrials.waiting_bound M.law H hb.1 hbest (2^l) ⊤
    simpa [H, q, deficiency, Local] using hh
  have hconcat (l) : q (l+1) ≤ (q l)^2 := by
    simpa [q, deficiency, pow_succ, Nat.mul_two, H] using RankTrials.q_concat M.law H (2^l)
  exact ⟨Dyadic.mass_lower hd hb.1 hb.2 q (fun l => (qb l).1) (fun l => (qb l).2) hwait,
    Dyadic.mass_upper hb.1 hb.2 _ (fun l => pow_nonneg (sub_nonneg.mpr (qb l).2) _)
      (fun l => pow_le_one₀ (sub_nonneg.mpr (qb l).2) (sub_le_self _ (qb l).1)) hK,
    Dyadic.sibling_detection q (fun l => (qb l).1) (fun l => (qb l).2) hconcat⟩

end ProbeModel
end
end QSat

