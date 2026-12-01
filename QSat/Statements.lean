import QSat.Model

/-! # Exact targets of Theorem 1 and Proposition 6

A uniform budget is a bound on the number of sampled vertices. For a
population smaller than the budget, the tester takes the whole population. -/

namespace QSat

noncomputable section

def SufficientBudget (k d : ℕ) (ε : ℝ) (b : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ Φ : Instance (Fin n) k d, Φ.Far ε →
    (3 / 4 : ℝ) ≤ Φ.rejectProb (min n b)

def UpperBound (k d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → SufficientBudget k d ε ⌈C / ε⌉₊

def DimensionLowerBound (k d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (3 * (k : ℝ) ^ k) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ ∃ Φ : Instance (Fin n) k d,
      Φ.Far ε ∧ Φ.OnlyRankOneProducts ∧
        ∀ q : ℕ, q ≤ n → (3 / 4 : ℝ) ≤ Φ.rejectProb q →
          (d : ℝ) / (4 * (k : ℝ) ^ (k - 1) * ε) ≤ q

/-- Minimum uniform worst-case vertex budget. Its existence in the range of
interest follows from the upper bound. -/
def sampleComplexity (k d : ℕ) (ε : ℝ) : ℕ :=
  sInf {b : ℕ | SufficientBudget k d ε b}

def LinearOrder (k d : ℕ) : Prop :=
  ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ η →
      c / ε ≤ sampleComplexity k d ε ∧ (sampleComplexity k d ε : ℝ) ≤ C / ε

def OptimalCanonicalSampling : Prop :=
  ∀ k d : ℕ, 0 < k → 0 < d →
    UpperBound k d ∧ (2 ≤ k → 2 ≤ d → DimensionLowerBound k d ∧ LinearOrder k d)

theorem linearOrder_of_bounds {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (upper : UpperBound k d) (lower : DimensionLowerBound k d) : LinearOrder k d := by
  obtain ⟨C, hC, hupper⟩ := upper
  let η := min 1 (1 / (3 * (k : ℝ) ^ k))
  refine ⟨d / (4 * (k : ℝ) ^ (k - 1)), C + 1, η, by positivity,
    by positivity, lt_min zero_lt_one (by positivity), ?_⟩
  intro ε hε hη
  have hε1 : ε ≤ 1 := le_trans hη (min_le_left _ _)
  have hb := hupper ε hε hε1
  have hex : {b : ℕ | SufficientBudget k d ε b}.Nonempty := ⟨_, hb⟩
  have hbest : SufficientBudget k d ε (sampleComplexity k d ε) := Nat.sInf_mem hex
  obtain ⟨n, hn, hpos, Φ, hfar, _, hl⟩ :=
    lower ε hε (le_trans hη (min_le_right _ _)) (sampleComplexity k d ε)
  constructor
  · have h := hl _ hn (by simpa [min_eq_right hn] using hbest n hpos Φ hfar)
    simpa only [div_div] using h
  · have hnat : sampleComplexity k d ε ≤ ⌈C / ε⌉₊ := Nat.sInf_le (s := {b | SufficientBudget k d ε b}) hb
    calc
      (sampleComplexity k d ε : ℝ) ≤ (⌈C / ε⌉₊ : ℝ) := by exact_mod_cast hnat
      _ ≤ C / ε + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C / ε)).le
      _ ≤ (C + 1) / ε := by rw [le_div_iff₀ hε]; field_simp; nlinarith

end
end QSat

