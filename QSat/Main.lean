import QSat.TreeBudget
import QSat.Reduction

/-! # Theorems 1 and 3 of “稠密量子 k-SAT 的最优线性规范抽样” -/
namespace QSat
noncomputable section

/-- Theorem 3, equation (3.1), for arbitrary word-dependent shared features. -/
theorem theorem3 {d D₀ p : ℕ} (hd : 0 < d) : PairedComparison d D₀ p :=
  pairedComparison_of_treeBudget hd (treeBudget hd)

/-- Equation (5.7), including a constant independent of n, m and the instance. -/
theorem iid_sampling {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) : IIDEstimate k d := by
  cases k with
  | zero => omega
  | succ s => exact iid_of_paired hd (theorem3 hd)

/-- Theorem 1, including the sharp order as ε tends to zero and Proposition 6. -/
theorem theorem1 : OptimalCanonicalSampling :=
  optimalCanonicalSampling_of_iid (fun _ _ hk hd => iid_sampling hk hd)

/-- The same theorem with the uniform upper bound, the hard instances and the
two-sided asymptotic all expanded, in the order used on page 1 of the paper. -/
theorem theorem1_explicit {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℕ, 0 < n →
      ∀ Φ : Instance (Fin n) k d, ε * (n : ℝ)^k ≤ Φ.distance →
        (3/4 : ℝ) ≤ Φ.rejectProb (min n ⌈C/ε⌉₊)) ∧
    (2 ≤ k → 2 ≤ d →
      (∀ ε : ℝ, 0 < ε → ε ≤ 1/(3 * (k : ℝ)^k) → ∀ N : ℕ,
        ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ ∃ Φ : Instance (Fin n) k d,
          ε * (n : ℝ)^k ≤ Φ.distance ∧ Φ.OnlyRankOneProducts ∧
            ∀ q : ℕ, q ≤ n → (3/4 : ℝ) ≤ Φ.rejectProb q →
              (d : ℝ)/(4 * (k : ℝ)^(k-1) * ε) ≤ q) ∧
      (∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η →
        c/ε ≤ sampleComplexity k d ε ∧ (sampleComplexity k d ε : ℝ) ≤ C/ε)) := by
  simpa only [UpperBound,SufficientBudget,DimensionLowerBound,LinearOrder,Instance.Far,Fintype.card_fin]
    using theorem1 k d hk hd

/-- The upper bound with the sampling convention and all quantifiers visible. -/
theorem theorem1_upper {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℕ, 0 < n →
      ∀ Φ : Instance (Fin n) k d, ε * (n : ℝ)^k ≤ Φ.distance →
        (3/4 : ℝ) ≤ Φ.rejectProb (min n ⌈C/ε⌉₊) :=
  (theorem1_explicit hk hd).1

theorem theorem1_order {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) : LinearOrder k d :=
  ((theorem1 k d (by omega) (by omega)).2 hk hd).2

end
end QSat
