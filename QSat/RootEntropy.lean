import QSat.Fibres

/-! # A transcript disclosing true positions has entropy ≥ (log 2) E|C| (§4.3) -/
namespace QSat.MarkedRecord
open Finset Real
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ} {X : Type*} [Fintype X]

theorem root_entropy (T : MarkedRecord m X) :
    log 2 * (𝔼 w : Word m, ((T.marked (T.record w)).card : ℝ)) ≤ ((Law.uniform (Word m)).map T.record).entropy := by
  have hs (w : Word m) : (classOf T.record w).card ≤ 2^(m - (T.marked (T.record w)).card) := by
    let B := T.marked (T.record w)
    let p (i : Fin m) : Finset Bool := if i ∈ B then {w i} else univ
    have hsub : classOf T.record w ⊆ Fintype.piFinset p := by
      intro v hv
      have he := (mem_classOf _ _ _).1 hv
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases hi : i ∈ B
      · have hh := T.correct v i (by rw [he]; exact hi)
        rw [he,T.correct w i hi] at hh
        simp [p,hi,hh]
      · simp [p,hi]
    apply (card_le_card hsub).trans_eq
    rw [Fintype.card_piFinset]
    have hj (i : Fin m) : (p i).card = if i ∈ B then 1 else 2 := by by_cases hi : i ∈ B <;> simp [p,hi]
    simp only [hj,prod_ite,prod_const,one_pow,one_mul,filter_notMem_eq_sdiff,
      card_sdiff_of_subset (subset_univ B),card_univ,Fintype.card_fin]
    rfl
  have hl (w : Word m) : log (classOf T.record w).card ≤
      (m - ((T.marked (T.record w)).card:ℝ)) * log 2 := by
    have hpos : 0 < (classOf T.record w).card := card_pos.mpr ⟨w,(mem_classOf ..).2 rfl⟩
    have hpow : ((classOf T.record w).card:ℝ) ≤ (2:ℝ)^(m-(T.marked (T.record w)).card) := by
      exact_mod_cast hs w
    have h := log_le_log (by exact_mod_cast hpos) hpow
    rw [log_pow,Nat.cast_sub (by simpa using card_le_univ (T.marked (T.record w)))] at h
    exact h
  have hm := expect_le_expect (s := univ) (fun w _ => hl w)
  rw [cell_entropy]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  simp only [expect_sub_distrib,expect_const univ_nonempty,
    mul_comm _ (log 2),mean_scale] at hm
  linarith only [hm]

end
end QSat.MarkedRecord
