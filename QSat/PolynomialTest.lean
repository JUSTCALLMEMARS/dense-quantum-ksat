import QSat.Evaluation
import QSat.Entropy

/-! # The entropy cost of a polynomial nonzero test (Lemma 5) -/
namespace QSat
open Finset Real MvPolynomial
noncomputable section

namespace Law
variable {Ω : Type*} [Fintype Ω]

def support (P : Law Ω) : Finset Ω := univ.filter fun w => 0 < P.mass w

@[simp] theorem mem_support {P : Law Ω} {w : Ω} : w ∈ P.support ↔ 0 < P.mass w := by
  simp [support]

theorem sum_support (P : Law Ω) : ∑ x ∈ P.support, P.mass x = 1 := by
  rw [← P.total]
  apply sum_subset (subset_univ _)
  intro x _ hx
  exact le_antisymm (le_of_not_gt (fun h => hx (mem_support.mpr h))) (P.nonneg x)

end Law

namespace Evaluation
variable {Ω σ : Type*} [Fintype Ω] (u : Ω → σ → ℂ)

/-- S₀ and S₁ are precisely the conditional supports of the two outcomes.
The zero-probability terms are multiplied by zero, as in (3.2). -/
theorem lemma5 {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (P : Law Ω) {A l : ℕ}
    (g : Fin l → MvPolynomial σ ℂ) (hg : ∀ i, (g i).totalDegree ≤ A) :
    let S₁ := P.support.filter (fun w => ∃ i, eval (u w) (g i) ≠ 0)
    let S₀ := P.support.filter (fun w => ∀ i, eval (u w) (g i) = 0)
    let p := ∑ w ∈ S₁, P.mass w
    binaryEntropy p + (1-p) * log (weight u ρ S₀) + p * log (weight u ρ S₁) ≤
      log (weight u ρ P.support) + A * log (1/ρ) * p := by
  classical
  obtain ⟨f, hf, he⟩ := combine_tests u P.support g hg
  let S₁ := P.support.filter (fun w => ∃ i, eval (u w) (g i) ≠ 0)
  let S₀ := P.support.filter (fun w => ∀ i, eval (u w) (g i) = 0)
  let p := ∑ w ∈ S₁, P.mass w
  let p₀ := ∑ w ∈ S₀, P.mass w
  have hS₁ : P.support.filter (fun w => eval (u w) f ≠ 0) = S₁ := by
    apply filter_congr
    exact he
  have hS₀ : P.support.filter (fun w => eval (u w) f = 0) = S₀ := by
    apply filter_congr
    intro w hw
    simpa using not_congr (he w hw)
  have hpart : p + p₀ = 1 := by
    rw [← P.sum_support]
    dsimp only [p,p₀]
    rw [← hS₁, ← hS₀]
    simpa only [not_not] using sum_filter_add_sum_filter_not P.support
      (fun w => eval (u w) f ≠ 0) P.mass
  have hp : 0 ≤ p := sum_nonneg fun w _ => P.nonneg w
  have hp₀ : 0 ≤ p₀ := sum_nonneg fun w _ => P.nonneg w
  let w₀ := weight u ρ S₀
  let w₁ := weight u ρ S₁
  have h₀ := weight_nonneg u hρ.le hρ'.le S₀
  have h₁ := weight_nonneg u hρ.le hρ'.le S₁
  have positive (T : Finset Ω) (h : 0 < ∑ x ∈ T, P.mass x) : 0 < weight u ρ T := by
    apply weight_pos u hρ hρ'
    by_contra! ht
    simp [ht] at h
  have hsplit := split_weight u hρ hρ' f hf P.support
  rw [hS₀, hS₁] at hsplit
  change w₀ + ρ^A*w₁ ≤ _ at hsplit
  let L : Law Bool := ⟨fun b => if b then p else p₀,
    fun b => by cases b <;> assumption, by simpa using hpart⟩
  let W (b : Bool) := if b then ρ^A*w₁ else w₀
  have hW (b : Bool) : 0 ≤ W b := by cases b; exact h₀; exact mul_nonneg (pow_nonneg hρ.le _) h₁
  have hpos (b : Bool) : 0 < L.mass b → 0 < W b := by
    cases b
    · exact positive S₀
    · exact fun h => mul_pos (pow_pos hρ _) (positive S₁ h)
  have hZ : 0 < w₀ + ρ^A*w₁ := by
    by_cases hh : 0 < p
    · exact add_pos_of_nonneg_of_pos h₀ (hpos true hh)
    · exact add_pos_of_pos_of_nonneg (hpos false (by change 0 < p₀; linarith)) (hW true)
  have hv := L.entropy_le_log_partition W hW hpos (by simpa [W, add_comm] using hZ)
  have hlog : p * log (ρ^A*w₁) = p * ((A : ℝ)*log ρ + log w₁) := by
    by_cases h : p = 0
    · simp [h]
    · rw [Real.log_mul (pow_pos hρ _).ne' (positive S₁ (lt_of_le_of_ne hp (Ne.symm h))).ne', Real.log_pow]
  have hcmp := Real.log_le_log hZ hsplit
  change binaryEntropy p + (1-p)*log w₀ + p*log w₁ ≤ log (weight u ρ P.support) + A * log (1/ρ)*p
  have h₀p : 1-p = p₀ := by linarith
  simp only [Law.entropy, Law.mean, L, W, Fintype.sum_bool, Bool.false_eq_true, if_false,
    if_true] at hv
  rw [hlog] at hv
  rw [binaryEntropy, h₀p, one_div, Real.log_inv]
  linarith [show log (ρ ^ A * w₁ + w₀) = log (w₀ + ρ ^ A * w₁) by rw [add_comm]]

end Evaluation
end
end QSat

