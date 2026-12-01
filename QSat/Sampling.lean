import QSat.Model

/-! # Uniform sampling without replacement (§6)

All counts are over unordered sets. The incidence identity also covers
the empty sample and the full sample. -/

namespace QSat
open Finset
open Instance
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k d q : ℕ}

omit [Fintype V] in
private theorem sum_inter_card (S : Finset (Finset V)) (R : Finset V) :
    ∑ C ∈ S, (C ∩ R).card = ∑ v ∈ R, (S.filter (fun C => v ∈ C)).card := by
  classical
  calc
    _ = ∑ C ∈ S, ∑ v ∈ R, if v ∈ C then 1 else 0 := by
      refine sum_congr rfl (fun C _ => ?_)
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp [and_comm]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.card_filter]

private theorem count_containing (v : V) (q : ℕ) :
    ((samples V q).filter (fun C => v ∈ C)).card =
      if q = 0 then 0 else (Fintype.card V - 1).choose (q - 1) := by
  classical
  cases q with
  | zero => simp [samples]
  | succ q =>
    simpa [samples] using Finset.card_filter_powersetCard_subset
      ({v} : Finset V) univ (q + 1) (subset_univ _) (by simp)

theorem sample_incidence (R : Finset V) (q : ℕ) :
    Fintype.card V * (∑ C ∈ samples V q, (C ∩ R).card) =
      R.card * ((samples V q).card * q) := by
  classical
  let a := if q = 0 then 0 else (Fintype.card V - 1).choose (q - 1)
  have h (T : Finset V) : ∑ C ∈ samples V q, (C ∩ T).card = T.card * a := by
    rw [sum_inter_card]
    simp [count_containing, a]
  have hu := h (univ : Finset V)
  have hs : ∑ C ∈ samples V q, C.card = (samples V q).card * q := by
    calc
      _ = ∑ _C ∈ samples V q, q := sum_congr rfl (fun _ hC => mem_samples.mp hC)
      _ = _ := by simp
  simp only [inter_univ, card_univ, hs] at hu
  rw [h, hu]
  ring

/-- The Markov estimate in Proposition 6. Any rejecting sample contains at
least d vertices from R. -/
theorem rejection_le_rare (Φ : Instance V k d) (R : Finset V) {threshold : ℕ}
    (hd : 0 < threshold) (hn : 0 < Fintype.card V) (hq : q ≤ Fintype.card V)
    (hacc : ∀ C ∈ samples V q, (C ∩ R).card < threshold → Φ.Accepts C) :
    Φ.rejectProb q ≤ (q : ℝ) * R.card / ((Fintype.card V : ℝ) * threshold) := by
  classical
  let S := samples V q
  let F := S.filter fun C => ¬Φ.Accepts C
  have hcount : F.card * threshold ≤ ∑ C ∈ S, (C ∩ R).card := by
    calc
      _ = ∑ _C ∈ F, threshold := by simp
      _ ≤ ∑ C ∈ F, (C ∩ R).card := by
        apply sum_le_sum
        intro C hC
        obtain ⟨hs, hf⟩ := mem_filter.mp hC
        exact le_of_not_gt (fun h => hf (hacc C hs h))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  have hnat := Nat.mul_le_mul_left (Fintype.card V) hcount
  rw [sample_incidence] at hnat
  have hs : 0 < S.card := by simpa [S] using Nat.choose_pos hq
  change (F.card : ℝ) / S.card ≤ _
  apply (div_le_div_iff₀ (by exact_mod_cast hs)
    (mul_pos (by exact_mod_cast hn) (by exact_mod_cast hd))).2
  have hr : (Fintype.card V : ℝ) * (F.card * threshold) ≤ (R.card : ℝ) * (S.card * q) := by
    exact_mod_cast hnat
  linarith only [show (F.card : ℝ) * ((Fintype.card V : ℝ) * threshold) ≤
      (q : ℝ) * R.card * S.card by convert hr using 1 <;> ring]

end
end QSat

