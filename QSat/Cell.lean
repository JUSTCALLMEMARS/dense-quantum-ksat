import QSat.Potential

/-! # Entropy and potential on a fibre of the uniform hidden word (§4.2).
Multiplying conditional expectations by fibre size makes successive binary
splits telescope using only finite sums. -/
namespace QSat
open Finset Real MvPolynomial
open scoped Classical
noncomputable section
namespace Evaluation
variable {Ω σ : Type*} [Fintype Ω] (u : Ω → σ → ℂ)

def logWeight (ρ : ℝ) (T : Finset Ω) := log (weight u ρ T)
def density (ρ : ℝ) (T : Finset Ω) := logWeight u ρ T - log T.card
def content (ρ : ℝ) (T : Finset Ω) := T.card * density u ρ T

omit [Fintype Ω] in
theorem logWeight_mono {ρ : ℝ} (hp : 0 < ρ) (hq : ρ < 1) {T S : Finset Ω}
    (hs : S ⊆ T) : logWeight u ρ S ≤ logWeight u ρ T := by
  by_cases he : S.Nonempty
  · exact log_le_log (weight_pos u hp hq he) (weight_mono u hp.le hq hs)
  · rw [not_nonempty_iff_eq_empty.mp he]
    have hzero : weight u ρ ∅ = 0 := by
      unfold weight
      have h (j : ℕ) : rank u ∅ j = 0 := Nat.eq_zero_of_le_zero (rank_le_card u ∅ j)
      simp [h]
    by_cases ht : T.Nonempty
    · simp [logWeight,hzero,log_nonneg (one_le_weight u hp.le hq ht)]
    · simp [not_nonempty_iff_eq_empty.mp ht]

def onCell (T : Finset Ω) (h : T.Nonempty) : Law Ω where
  mass w := if w ∈ T then (T.card : ℝ)⁻¹ else 0
  nonneg w := by split <;> positivity
  total := by simp [Nat.ne_of_gt (card_pos.mpr h)]

@[simp] theorem cell_support (T : Finset Ω) (h : T.Nonempty) : (onCell T h).support = T := by
  ext w
  have hh : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr h
  rw [Law.mem_support]
  by_cases hw : w ∈ T <;> simp [onCell,hw,hh]

private theorem log_fraction (a n : ℝ) (hn : n ≠ 0) :
    n * ((a/n)*log (a/n)) = a*log a - a*log n := by
  by_cases h : a = 0
  · simp [h]
  · rw [log_div h hn]; field_simp

omit [Fintype Ω] in
private theorem content_split {ρ : ℝ} {T S N : Finset Ω}
    (hn : T.Nonempty) (hc : S.card + N.card = T.card) :
    let p := (N.card:ℝ)/T.card
    content u ρ S + content u ρ N - content u ρ T =
      T.card * (binaryEntropy p + (1-p)*logWeight u ρ S + p*logWeight u ρ N - logWeight u ρ T) := by
  intro p
  have hT : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hn).ne'
  have h : (S.card : ℝ) + N.card = T.card := by exact_mod_cast hc
  have he : 1-p = (S.card:ℝ)/T.card := by dsimp [p]; apply (eq_div_iff hT).2; field_simp; linarith
  simp only [content,density,binaryEntropy,he,p]
  have h₁ := log_fraction (N.card:ℝ) T.card hT
  have h₂ := log_fraction (S.card:ℝ) T.card hT
  field_simp [hT] at h₁ h₂ ⊢
  linear_combination h₁ + h₂ - log T.card * h

/-- A predicate detected by polynomial evaluation on the actual features. -/
def Algebraic (D : ℕ) (test : Ω → Prop) : Prop :=
  ∃ f : MvPolynomial σ ℂ, f.totalDegree ≤ D ∧ ∀ w, test w ↔ eval (u w) f ≠ 0

theorem polynomial_split {ρ : ℝ} (hp : 0 < ρ) (hq : ρ < 1) {D : ℕ} {test : Ω → Prop}
    (h : Algebraic u D test) (T : Finset Ω) :
    content u ρ (T.filter (fun w => ¬test w)) + content u ρ (T.filter test) ≤
      content u ρ T + (D * log (1/ρ)) * (T.filter test).card := by
  classical
  obtain ⟨f,hf,he⟩ := h
  by_cases ht : T.Nonempty
  · let S := T.filter (fun w => ¬test w)
    let N := T.filter test
    have hc : S.card+N.card=T.card := by simpa [S,N,add_comm] using card_filter_add_card_filter_not (s := T) test
    let P := onCell T ht
    have hv := lemma5 u hp hq P (fun _ : Fin 1 => f) (fun _ => hf)
    simp only [P,cell_support,exists_const,forall_const,← he,← not_ne_iff] at hv
    have hm : ∑ w ∈ N, P.mass w = (N.card:ℝ)/T.card := by
      simp only [P,onCell]
      rw [sum_congr rfl (g := fun _ => (T.card:ℝ)⁻¹) (fun w hw => if_pos (filter_subset _ _ hw))]
      simp [div_eq_mul_inv,N]
    change binaryEntropy (∑ w ∈ N, P.mass w) + (1-(∑ w ∈ N, P.mass w))*log (weight u ρ S) +
      (∑ w ∈ N, P.mass w)*log (weight u ρ N) ≤ log (weight u ρ T) +
      D*log (1/ρ)*(∑ w ∈ N, P.mass w) at hv
    rw [hm] at hv
    have hi := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg T.card)
    have hT : (T.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ht).ne'
    have hs := content_split u (ρ := ρ) ht hc
    change content u ρ S + content u ρ N ≤ content u ρ T + _ * N.card
    unfold logWeight at hs
    have hcancel : (T.card:ℝ) * ((D:ℝ) * log (1/ρ) * ((N.card:ℝ)/T.card)) =
        (D:ℝ) * log (1/ρ) * N.card := by field_simp
    linarith
  · simp [not_nonempty_iff_eq_empty.mp ht,content]

omit [Fintype Ω] in
/-- The bit is guessed to be false. Only the true branch pays the extra five. -/
theorem correction_split {ρ : ℝ} (hp : 0 < ρ) (hq : ρ < 1) (T : Finset Ω) (wrong : Ω → Prop) :
    content u ρ (T.filter (fun w => ¬wrong w)) + content u ρ (T.filter wrong) ≤
      content u ρ T + 0.01*T.card + 5*(T.filter wrong).card := by
  classical
  by_cases ht : T.Nonempty
  · let S := T.filter (fun w => ¬wrong w)
    let N := T.filter wrong
    have hc : S.card+N.card=T.card := by simpa [S,N,add_comm] using card_filter_add_card_filter_not (s := T) wrong
    let p := (N.card:ℝ)/T.card
    have hT : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr ht
    have h0 : 0 ≤ p := by dsimp [p]; positivity
    have h1 : p ≤ 1 := (div_le_one hT).mpr (by exact_mod_cast card_le_card (filter_subset _ _))
    have hc' := binary_correction_five h0 h1
    have hs := content_split u (ρ := ρ) ht hc
    have h₀ := mul_le_mul_of_nonneg_left (logWeight_mono u hp hq (show S ⊆ T from filter_subset _ _)) (sub_nonneg.mpr h1)
    have h₁ := mul_le_mul_of_nonneg_left (logWeight_mono u hp hq (show N ⊆ T from filter_subset _ _)) h0
    change _ = (T.card:ℝ) * (binaryEntropy p + _ + _ - _) at hs
    change content u ρ S + content u ρ N ≤ content u ρ T + _ + 5*N.card
    have hle : binaryEntropy p + (1-p)*logWeight u ρ S + p*logWeight u ρ N - logWeight u ρ T ≤ 0.01+5*p := by linarith
    have he : (T.card:ℝ)*p = N.card := by dsimp [p]; field_simp
    linarith [mul_le_mul_of_nonneg_left hle hT.le]
  · simp [not_nonempty_iff_eq_empty.mp ht,content]

end Evaluation
end
end QSat
