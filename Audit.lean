import QSat

/-! Recheck the public entry point, the sample convention, and the dependencies
of the main mathematical statements with `lake env lean Audit.lean`. -/
open QSat

example : OptimalCanonicalSampling := theorem1

example {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℕ, 0 < n →
      ∀ Φ : Instance (Fin n) k d, ε * (n : ℝ)^k ≤ Φ.distance →
        (3/4 : ℝ) ≤ Φ.rejectProb (min n ⌈C/ε⌉₊) := theorem1_upper hk hd

example {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) (ε : ℝ)
    (hε : 0 < ε) (hsmall : ε ≤ 1/(3 * (k : ℝ)^k)) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ ∃ Φ : Instance (Fin n) k d,
      ε * (n : ℝ)^k ≤ Φ.distance ∧ Φ.OnlyRankOneProducts ∧
      ∀ q : ℕ, q ≤ n → (3/4 : ℝ) ≤ Φ.rejectProb q →
        (d : ℝ)/(4 * (k : ℝ)^(k-1) * ε) ≤ q :=
  ((theorem1_explicit (by omega : 0 < k) (by omega : 0 < d)).2 hk hd).1 ε hε hsmall N

#print axioms QSat.theorem1
#print axioms QSat.theorem1_explicit
#print axioms QSat.theorem1_upper
#print axioms QSat.theorem1_order
#print axioms QSat.Law.lemma2
#print axioms QSat.theorem3
#print axioms QSat.Evaluation.lemma4
#print axioms QSat.Evaluation.lemma5
#print axioms QSat.treeBudget
#print axioms QSat.optimal_derivative
#print axioms QSat.iid_sampling
#print axioms QSat.proposition6
#print axioms QSat.upper_coefficient_lower
#print axioms QSat.DiagonalLower.construction
#print axioms QSat.ClassicalCSP.classical_order
