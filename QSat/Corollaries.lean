import QSat.Main
import QSat.DiagonalLower

/-! # Consequences for the upper-bound constant and classical finite alphabets (§§6.2–6.3) -/
namespace QSat
open Finset
noncomputable section

/-- Every positive coefficient in a uniform ceiling bound satisfies the dimension lower bound. -/
theorem upper_coefficient_lower {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) {C : ℝ} (hC : 0 < C)
    (hupper : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → SufficientBudget k d ε ⌈C / ε⌉₊) :
    (d : ℝ) / (4 * (k : ℝ) ^ (k - 1)) ≤ C := by
  let c := (d : ℝ) / (4 * (k : ℝ) ^ (k - 1))
  change c ≤ C
  by_contra! hlt
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let η := min 1 (1 / (3 * (k : ℝ) ^ k))
  let ε := min η ((c-C)/2)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hε : 0 < ε := lt_min hη (by linarith)
  have hεη : ε ≤ η := min_le_left _ _
  let b := ⌈C / ε⌉₊
  obtain ⟨n,hn,hnpos,Φ,hfar,_,hl⟩ :=
    proposition6 hk hd ε hε (hεη.trans (min_le_right _ _)) b
  have hrej := hupper ε hε (hεη.trans (min_le_left _ _)) n hnpos Φ hfar
  change (3/4 : ℝ) ≤ Φ.rejectProb (min n b) at hrej
  rw [min_eq_right hn] at hrej
  have hneeded : c/ε ≤ b := by
    simpa only [c,div_div] using hl b hn hrej
  have hlower := (div_le_iff₀ hε).mp hneeded
  have hceil : (b : ℝ) < C/ε + 1 := Nat.ceil_lt_add_one (div_nonneg hC.le hε.le)
  have hmul := mul_lt_mul_of_pos_right hceil hε
  rw [add_mul,div_mul_cancel₀ _ hε.ne',one_mul] at hmul
  have hgap : ε ≤ (c-C)/2 := min_le_right _ _
  linarith

namespace ClassicalCSP
variable {V : Type*} [Fintype V] [DecidableEq V] {k d : ℕ}

/-- The tester accepts precisely when a classical labeling passes every induced support. -/
def Accepts (F : ClassicalCSP V k d) (C : Finset V) : Prop :=
  ∃ a : V → Fin d, ∀ e ⊆ C, ¬F.forbidden e (fun i => a i)

def distance (F : ClassicalCSP V k d) : ℕ :=
  sInf {j : ℕ | ∃ R : Finset (Finset V), R.card = j ∧
    ∃ a : V → Fin d, ∀ e, e ∉ R → ¬F.forbidden e (fun i => a i)}

open scoped Classical in
def rejectProb (F : ClassicalCSP V k d) (q : ℕ) : ℝ :=
  ((Instance.samples V q).filter (fun C => ¬F.Accepts C)).card / ((Instance.samples V q).card : ℝ)

theorem distance_eq_diagonal (F : ClassicalCSP V k d) (hd : 0 < d) :
    F.distance = F.diagonal.distance := (F.same_deletion_distance hd).csInf_eq

theorem rejectProb_eq_diagonal (F : ClassicalCSP V k d) (q : ℕ) :
    F.rejectProb q = F.diagonal.rejectProb q := by
  classical
  unfold rejectProb Instance.rejectProb
  apply congrArg (fun S : Finset (Finset V) => (S.card : ℝ) / ((Instance.samples V q).card : ℝ))
  ext C
  constructor
  · intro h
    obtain ⟨hs,ha⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hs, fun hz => ha ((F.accepts_iff C).mp hz)⟩
  · intro h
    obtain ⟨hs,ha⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hs, fun hz => ha ((F.accepts_iff C).mpr hz)⟩

def SufficientBudget (k d : ℕ) (ε : ℝ) (b : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ F : ClassicalCSP (Fin n) k d, ε * (n : ℝ)^k ≤ F.distance →
    (3/4 : ℝ) ≤ F.rejectProb (min n b)

def sampleComplexity (k d : ℕ) (ε : ℝ) : ℕ := sInf {b : ℕ | SufficientBudget k d ε b}

theorem upper {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → SufficientBudget k d ε ⌈C/ε⌉₊ := by
  obtain ⟨C,hC,H⟩ := theorem1_upper hk hd
  refine ⟨C,hC,?_⟩
  intro ε hε hε' n hn F hfar
  rw [F.distance_eq_diagonal hd] at hfar
  rw [F.rejectProb_eq_diagonal]
  exact H ε hε hε' n hn F.diagonal hfar

/-- For each large population the two-block construction forces the stated threshold. -/
theorem lower {s d : ℕ} (hs : 0 < s) (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (hsmall : ε ≤ 1/(4*DiagonalLower.J s)) (n : ℕ)
    (hn : 6*(s+1) ≤ n) (hnε : 1/ε ≤ n) :
    ∃ F : ClassicalCSP (Fin n) (s+1) d, ε * (n : ℝ)^(s+1) ≤ F.distance ∧
      ∀ q : ℕ, q ≤ n → (3/4 : ℝ) ≤ F.rejectProb q → 3/(4 * DiagonalLower.J s * ε) ≤ q := by
  obtain ⟨F,hfar,hbound⟩ := DiagonalLower.construction hs hd hε hsmall n hn hnε
  refine ⟨F,?_,?_⟩
  · simpa [F.distance_eq_diagonal (by omega : 0 < d),Instance.Far] using hfar
  · intro q hq hrej
    rw [F.rejectProb_eq_diagonal] at hrej
    have hJ : 0 < DiagonalLower.J s := by unfold DiagonalLower.J; positivity
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hrej.trans (hbound q hq)]

/-- The classical worst-case canonical sample complexity is Θ(1/ε) for fixed k,d ≥ 2. -/
theorem classical_order {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) :
    ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η →
      c/ε ≤ sampleComplexity k d ε ∧ (sampleComplexity k d ε : ℝ) ≤ C/ε := by
  cases k with
  | zero => omega
  | succ s =>
    have hJ : 0 < DiagonalLower.J s := by unfold DiagonalLower.J; positivity
    obtain ⟨C,hC,H⟩ := upper (k := s+1) (d := d) (by omega) (by omega)
    let η := min 1 (1/(4*DiagonalLower.J s))
    refine ⟨3/(4*DiagonalLower.J s), C+1, η, by positivity, by positivity,
      lt_min zero_lt_one (by positivity), ?_⟩
    intro ε hε hη
    have hε1 : ε ≤ 1 := hη.trans (min_le_left _ _)
    have hsuff := H ε hε hε1
    let b := sampleComplexity (s+1) d ε
    have hbest : SufficientBudget (s+1) d ε b :=
      Nat.sInf_mem (s := {t : ℕ | SufficientBudget (s+1) d ε t}) ⟨_,hsuff⟩
    let n := max (6*(s+1)) (max ⌈1/ε⌉₊ b)
    have hlarge : 6*(s+1) ≤ n := le_max_left _ _
    have hsize : 1/ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (le_trans (le_max_left ⌈1/ε⌉₊ b) (le_max_right (6*(s+1)) _)))
    have hbn : b ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨F,hfar,hl⟩ := lower (by omega : 0 < s) hd hε (hη.trans (min_le_right _ _)) n hlarge hsize
    constructor
    · simpa only [div_div] using hl b hbn (by simpa only [min_eq_right hbn] using hbest n (by omega) F hfar)
    · calc
        (b : ℝ) ≤ (⌈C/ε⌉₊ : ℝ) := by
          exact_mod_cast Nat.sInf_le (s := {t : ℕ | SufficientBudget (s+1) d ε t}) hsuff
        _ ≤ C/ε + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C/ε)).le
        _ ≤ (C+1)/ε := by rw [le_div_iff₀ hε,add_mul,div_mul_cancel₀ _ hε.ne',one_mul]; linarith

end ClassicalCSP
end
end QSat
