import QSat.Statements
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The unary case (§6.1), including the exact binomial acceptance law -/

namespace QSat
open Finset Instance
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

theorem passes_congr {k : ℕ} (Φ : Instance V k d) (e : Finset V)
    {z w : Assignment V d} (he : ∀ v ∈ e, z v = w v) : Φ.Passes z e ↔ Φ.Passes w e := by
  unfold Instance.Passes
  have h : (fun i : e => (z i).val) = fun i : e => (w i).val :=
    funext fun i => congrArg Subtype.val (he i i.property)
  rw [h]

def unaryGood (Φ : Instance V 1 d) : Finset V := by
  classical exact univ.filter fun v => ∃ z, Φ.Passes z {v}

private theorem unary_optimal (Φ : Instance V 1 d) (hd : 0 < d) :
    ∃ w : Assignment V d, ∀ v, Φ.Passes w {v} ↔ v ∈ unaryGood Φ := by
  classical
  let w (v : V) : State d :=
    if h : ∃ z, Φ.Passes z {v} then h.choose v else standardState hd
  refine ⟨w, fun v => ?_⟩
  simp only [unaryGood, mem_filter, mem_univ, true_and]
  refine ⟨fun h => ⟨w, h⟩, fun h => ?_⟩
  apply (passes_congr Φ {v} (z := h.choose) (w := w) ?_).mp h.choose_spec
  intro x hx
  obtain rfl := mem_singleton.mp hx
  simp [w, h]

theorem unary_distance (Φ : Instance V 1 d) (hd : 0 < d) :
    Φ.distance = Fintype.card V - (unaryGood Φ).card := by
  classical
  let bad := (univ : Finset V) \ unaryGood Φ
  have hcard : bad.card = Fintype.card V - (unaryGood Φ).card := by
    simp [bad, card_sdiff_of_subset]
  have hinj : Function.Injective (fun v : V => ({v} : Finset V)) := by
    intro a b h
    simpa using h
  have hl (z : Assignment V d) : bad.image (fun v => {v}) ⊆ Φ.violations z := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    apply Instance.mem_violations.mpr
    intro h
    exact (mem_sdiff.mp hv).2 (by simpa [unaryGood] using (show ∃ z, Φ.Passes z {v} from ⟨z, h⟩))
  obtain ⟨w, hw⟩ := unary_optimal Φ hd
  have hu : Φ.violations w ⊆ bad.image (fun v => {v}) := by
    intro e he
    have hf := Instance.mem_violations.mp he
    by_cases h : e.card = 1
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h
      exact mem_image.mpr ⟨v, mem_sdiff.mpr ⟨mem_univ _, fun hv => hf ((hw v).2 hv)⟩, rfl⟩
    · apply False.elim (hf (Instance.passes_of_bot (Φ.absent e ?_) _))
      by_cases he0 : e.card = 0
      · exact Or.inl (card_eq_zero.mp he0)
      · exact Or.inr (by omega)
  obtain ⟨z, hz⟩ := Φ.distance_attained hd
  have h₁ := card_le_card (hl z)
  have h₂ := card_le_card hu
  rw [Finset.card_image_of_injective _ hinj, hz, hcard] at h₁
  rw [Finset.card_image_of_injective _ hinj, hcard] at h₂
  exact le_antisymm ((Φ.distance_le w).trans h₂) h₁

theorem unary_accepts (Φ : Instance V 1 d) (hd : 0 < d) (C : Finset V) :
    Φ.Accepts C ↔ C ⊆ unaryGood Φ := by
  classical
  constructor
  · rintro ⟨z, hz⟩ v hv
    simp only [unaryGood, mem_filter, mem_univ, true_and]
    exact ⟨z, hz {v} (singleton_subset_iff.mpr hv)⟩
  · intro h
    obtain ⟨w, hw⟩ := unary_optimal Φ hd
    refine ⟨w, fun e he => ?_⟩
    by_cases h1 : e.card = 1
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
      exact (hw v).2 (h (singleton_subset_iff.mp he))
    · apply Instance.passes_of_bot (Φ.absent e ?_)
      by_cases h0 : e.card = 0
      · exact Or.inl (card_eq_zero.mp h0)
      · exact Or.inr (by omega)

theorem unary_rejectProb (Φ : Instance V 1 d) (hd : 0 < d) (q : ℕ) (hq : q ≤ Fintype.card V) :
    Φ.rejectProb q = 1 - ((unaryGood Φ).card.choose q : ℝ) / (Fintype.card V).choose q := by
  classical
  let S := samples V q
  have h : S.filter Φ.Accepts = (unaryGood Φ).powersetCard q := by
    ext C
    simp [S, unary_accepts Φ hd, and_comm]
  have hn := Finset.card_filter_add_card_filter_not (s := S) Φ.Accepts
  rw [h, card_powersetCard] at hn
  have hpos : 0 < S.card := by simpa [S] using Nat.choose_pos hq
  change (((S.filter fun C => ¬Φ.Accepts C).card : ℝ) / S.card) = _
  rw [← card_samples (V := V)]
  change _ = 1 - _ / (S.card : ℝ)
  field_simp
  have hreal : (((unaryGood Φ).card.choose q : ℕ) : ℝ) +
      (S.filter fun C => ¬Φ.Accepts C).card = S.card := by exact_mod_cast hn
  linarith

/-- The probability of avoiding the bad vertices is at most the corresponding
with-replacement probability. Cross multiplication keeps zero cases exact. -/
theorem choose_pow_le (g n q : ℕ) (hg : g ≤ n) :
    g.choose q * n ^ q ≤ n.choose q * g ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hdiff : (g - q) * n ≤ (n - q) * g := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm g n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left q hg) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
    calc
      g.choose (q + 1) * n ^ (q + 1) * (q + 1) =
          (g.choose (q + 1) * (q + 1)) * n ^ (q + 1) := by ring
      _ = (g.choose q * n ^ q) * ((g - q) * n) := by rw [Nat.choose_succ_right_eq, pow_succ]; ring
      _ ≤ (n.choose q * g ^ q) * ((n - q) * g) := Nat.mul_le_mul ih hdiff
      _ = (n.choose (q + 1) * (q + 1)) * g ^ (q + 1) := by rw [Nat.choose_succ_right_eq, pow_succ]; ring
      _ = n.choose (q + 1) * g ^ (q + 1) * (q + 1) := by ring

theorem unary_upper (hd : 0 < d) : UpperBound 1 d := by
  refine ⟨Real.log 4, Real.log_pos (by norm_num), ?_⟩
  intro ε hε _ n hn Φ hfar
  let m := ⌈Real.log 4 / ε⌉₊
  have hdist : ε * n ≤ Φ.distance := by simpa [Instance.Far] using hfar
  by_cases hm : n ≤ m
  · have hp : 0 < Φ.distance := by
      exact_mod_cast lt_of_lt_of_le (mul_pos hε (by exact_mod_cast hn)) hdist
    have hf : Φ.rejectProb n = 1 := by simpa using Φ.full_reject hd hp
    rw [min_eq_left hm, hf]
    norm_num
  · have hm' : m ≤ n := by omega
    rw [min_eq_right hm', unary_rejectProb Φ hd _ (by simpa using hm'), Fintype.card_fin]
    let g := (unaryGood Φ).card
    have hg : g ≤ n := by simpa [g] using (unaryGood Φ).card_le_univ
    rw [unary_distance Φ hd, Fintype.card_fin, Nat.cast_sub hg] at hdist
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hratio : (g : ℝ) / n ≤ Real.exp (-ε) := by
      calc
        _ ≤ 1 - ε := (div_le_iff₀ hn').2 (by dsimp [g]; nlinarith)
        _ ≤ _ := by linarith [Real.add_one_le_exp (-ε)]
    have hc : ((g.choose m : ℕ) : ℝ) / n.choose m ≤ ((g : ℝ) / n) ^ m := by
      rw [div_pow, div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos hm') (pow_pos hn' m)]
      exact_mod_cast (show g.choose m * n ^ m ≤ g ^ m * n.choose m by
        simpa [Nat.mul_comm (n.choose m)] using choose_pow_le g n m hg)
    have hmε : Real.log 4 ≤ m * ε := (div_le_iff₀ hε).1 (Nat.le_ceil _)
    have htail : (Real.exp (-ε)) ^ m ≤ (1 / 4 : ℝ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]
      apply Real.exp_le_exp.mpr
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
      linarith
    have := hc.trans ((pow_le_pow_left₀ (by positivity) hratio m).trans htail)
    change (3 / 4 : ℝ) ≤ 1 - (g.choose m : ℝ) / n.choose m
    linarith

end
end QSat

