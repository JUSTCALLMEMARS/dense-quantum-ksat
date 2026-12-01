import QSat.Ordered
import QSat.Coupling
import QSat.Unary
import QSat.Lower

/-! # From the i.i.d. estimate (5.7) to the canonical main theorem -/

namespace QSat
open Finset Instance
noncomputable section

/-- Equation (5.7); the quantifier on B precedes n, the instance, and m. -/
def IIDEstimate (k d : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 0 < n → ∀ (Φ : Instance (Fin n) k d) (m : ℕ),
    0 < m → 0 < delta Φ → iidAccept (topPart Φ) m ≤ B / (m * delta Φ)

theorem mixed_upper_of_iid {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (hiid : IIDEstimate k d) : UpperBound k d := by
  classical
  obtain ⟨B, hB, htest⟩ := hiid
  let f : ℝ := k.factorial
  have hf : 0 < f := by dsimp [f]; positivity
  let C := max (2 * ((k - 1 : ℕ) : ℝ)) (8 * B / f)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro ε hε _ n hn Φ hfar
  let m := ⌈C / ε⌉₊
  have hmε : C ≤ m * ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hdist : ε * (n : ℝ) ^ k ≤ Φ.distance := by simpa [Far] using hfar
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases hnm : n ≤ m
  · have hp : 0 < Φ.distance := by exact_mod_cast (mul_pos hε (pow_pos hn' k)).trans_le hdist
    have hfull : Φ.rejectProb n = 1 := by simpa using Φ.full_reject hd hp
    rw [min_eq_left hnm, hfull]
    norm_num
  · have hm : m ≤ n := by omega
    have hm' : (0 : ℝ) < m := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h hε.le]
    have hpow : (n : ℝ) ^ k = n ^ (k - 1) * (n : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hsize : 2 * ((k-1 : ℕ) : ℝ) ≤ n * ε :=
      (le_max_left _ _).trans (hmε.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hε.le))
    have hcount := mixed_distance Φ hd (by simpa using hn)
    rw [Fintype.card_fin] at hcount
    have hr : (Φ.distance : ℝ) ≤ (topPart Φ).distance +
        ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ (k - 1) := by exact_mod_cast hcount
    have hD : ε * (n : ℝ)^k ≤ 2 * (topPart Φ).distance := by
      rw [hpow] at hdist ⊢
      linarith [mul_le_mul_of_nonneg_right hsize (pow_nonneg hn'.le (k-1))]
    have hδ : f * ε / 2 ≤ delta Φ := by
      unfold delta
      rw [Fintype.card_fin, le_div_iff₀ (pow_pos hn' k)]
      change _ ≤ f * _
      linarith [mul_le_mul_of_nonneg_left hD hf.le]
    have hδpos := lt_of_lt_of_le (by positivity : 0 < f * ε / 2) hδ
    have hbudget : 8 * B ≤ (m * ε) * f := (div_le_iff₀ hf).mp ((le_max_right _ _).trans hmε)
    have hsmall : B / (m * delta Φ) ≤ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ (mul_pos hm' hδpos)]
      linarith [mul_le_mul_of_nonneg_left hδ hm'.le]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hcouple := canonical_le_iid Φ m (by simpa using hm)
    have htop : iidAccept Φ m ≤ iidAccept (topPart Φ) m := by
      apply Finset.expect_le_expect
      intro x _
      unfold acceptsIndicator
      split_ifs with ha hb
      all_goals norm_num
      exact hb (top_accepts ha)
    have h := hcouple.trans (htop.trans ((htest n hn Φ m (by exact_mod_cast hm') hδpos).trans hsmall))
    rw [min_eq_right hm]
    linarith

/-- Assembly of Theorem 1 from (5.7). -/
theorem optimalCanonicalSampling_of_iid
    (h : ∀ k d : ℕ, 2 ≤ k → 0 < d → IIDEstimate k d) : OptimalCanonicalSampling := by
  intro k d hk hd
  have upper : UpperBound k d := by
    by_cases h1 : k = 1
    · subst k
      exact unary_upper hd
    · exact mixed_upper_of_iid (by omega) hd (h k d (by omega) hd)
  exact ⟨upper, fun hk₂ hd₂ => ⟨proposition6 hk₂ hd₂,
    linearOrder_of_bounds hk hd upper (proposition6 hk₂ hd₂)⟩⟩

end
end QSat

