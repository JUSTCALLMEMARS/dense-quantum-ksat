import QSat.TreeMeans

/-! # Telescoping the tree and letting the depth tend to infinity (§4.4) -/
namespace QSat
open Finset Filter Real
open scoped Classical BigOperators Topology
noncomputable section
variable {m d p D₀ r : ℕ}
namespace Transcript
variable (C : Word m → Finset (Fin m))
instance : Finite (Transcript C) := Finite.of_injective Transcript.code (by
  rintro ⟨a,ha,hb⟩ ⟨b,hb',hc⟩ he
  cases he
  rfl)
instance : Nonempty (Transcript C) := ⟨{
  code := classOf id
  fibre := classOf_class id
  certifies := fun w v h => by
    have he : w = v := (same_class id w v).mp h
    subst v
    exact ⟨rfl, fun _ _ => rfl⟩ }⟩
end Transcript

namespace ProbeModel
variable (M : ProbeModel m d p D₀ r)
private def bestTranscript {h : ℕ} (x : Draw r h) : Transcript (M.marked x) := by
  let := Fintype.ofFinite (Transcript (M.marked x))
  exact (univ.exists_min_image (M.score x) univ_nonempty).choose

private theorem bestTranscript_le {h : ℕ} (x : Draw r h) (T : Transcript (M.marked x)) :
    M.score x (M.bestTranscript x) ≤ M.score x T := by
  let := Fintype.ofFinite (Transcript (M.marked x))
  exact (univ.exists_min_image (M.score x) univ_nonempty).choose_spec.2 _ (mem_univ T)

private def minScore {h : ℕ} (x : Draw r h) := M.score x (M.bestTranscript x)
private def levelScore (l : ℕ) := (M.nodeLaw (2^l)).mean M.minScore

private theorem mean_lower (hd : 0 < d) (l : ℕ) : 0 ≤ M.levelScore l := by
  have ha : 0 ≤ overlapCoefficient := by unfold overlapCoefficient; linarith [Real.log_two_gt_d9]
  rw [← (M.nodeLaw (2^l)).mean_const 0]
  apply (M.nodeLaw _).mean_mono
  intro x
  exact (mul_nonneg ha (expect_nonneg (fun w _ => Nat.cast_nonneg (M.marked x w).card))).trans
    (M.score_lower hd x _)

private theorem mean_leaf (hd : 0 < d) : M.levelScore 0 ≤ leafCap d D₀ p + 5*M.trained 0 := by
  have h := (M.nodeLaw 1).mean_mono (fun x => (M.bestTranscript_le x _).trans (M.leaf_bound hd x))
  simp only [Law.mean_add,Law.mean_const,Law.mean_mul] at h
  rw [← M.mean_trainCost]
  exact h

private theorem mean_step (hd : 0 < d) (l : ℕ) :
    M.levelScore (l+1) ≤ 2*M.levelScore l - overlapCoefficient*M.bothHeld l +
      matchCoefficient*(M.held l + M.trained l) + 5*M.trained (l+1) := by
  let h := 2^l
  let P := M.nodeLaw h
  have havg := P.mean_mono (fun x => P.mean_mono (fun y =>
    (M.bestTranscript_le (mergeDraw x y) _).trans
      (M.parent_bound hd x y (M.bestTranscript x) (M.bestTranscript y))))
  change P.mean (fun x => P.mean (fun y => M.minScore (mergeDraw x y))) ≤
    P.mean (fun x => P.mean (fun y => M.minScore x + M.minScore y - overlapCoefficient*M.intersectionCount x y +
      matchCoefficient*M.markedCount y + 5*M.trainCost (mergeDraw x y))) at havg
  have hs : 2^(l+1) = h+h := by simp [h,pow_succ,Nat.mul_two]
  have hparent (f : Draw r (h+h) → ℝ) : P.mean (fun x => P.mean (fun y => f (mergeDraw x y))) =
      (M.nodeLaw (h+h)).mean f := (M.nodeLaw_merge _).symm
  simp only [Law.mean_add,Law.mean_sub,Law.mean_mul,Law.mean_const,hparent] at havg
  have htr : (M.nodeLaw (h+h)).mean M.trainCost = M.trained (l+1) := hs ▸ M.mean_trainCost (l+1)
  have hsco : (M.nodeLaw (h+h)).mean M.minScore = M.levelScore (l+1) := by unfold levelScore; rw [hs]
  change _ ≤ _ at havg
  rw [htr,hsco] at havg
  have ha : 0 ≤ overlapCoefficient := by unfold overlapCoefficient; linarith [Real.log_two_gt_d9]
  have hc : 0 ≤ matchCoefficient := Real.log_nonneg (by norm_num)
  have ho : M.bothHeld l ≤ P.mean (fun x => P.mean (fun y => M.intersectionCount x y)) := M.mean_intersection l
  have hm : P.mean M.markedCount ≤ M.held l + M.trained l := M.mean_markedCount l
  change M.levelScore (l+1) ≤ 2*(P.mean M.minScore) - _ + _ + _
  linarith only [havg,mul_le_mul_of_nonneg_left ho ha,mul_le_mul_of_nonneg_left hm hc]

private def levelTerm (j : ℕ) := (1/2:ℝ)^j * (overlapCoefficient/2 * M.bothHeld j -
  matchCoefficient/2 * (M.held j+M.trained j) - 5*M.trained j)

theorem finite_tree_budget (hd : 0 < d) (l : ℕ) :
    (1/2:ℝ)^l * (M.levelScore l - 5*M.trained l) + ∑ j ∈ range l, M.levelTerm j ≤ leafCap d D₀ p := by
  induction l with
  | zero => simpa using (sub_le_iff_le_add.mpr (M.mean_leaf hd))
  | succ l ih =>
    rw [pow_succ,sum_range_succ,levelTerm]
    have hs := mul_le_mul_of_nonneg_left (M.mean_step hd l) (by positivity : 0 ≤ (1/2:ℝ)^l)
    linarith only [hs,ih]

theorem detection_unit (w : Word m) (i : Fin m) (b : Bool) (l : ℕ) :
    0 ≤ M.detection w i b l ∧ M.detection w i b l ≤ 1 := by
  have ⟨hq,hq'⟩ := RankTrials.q_bounds M.law (M.kernel w i b) (2^l) ⊤
  exact ⟨pow_nonneg (sub_nonneg.mpr hq') _,pow_le_one₀ (sub_nonneg.mpr hq') (sub_le_self _ hq)⟩

private theorem limit_budgetTerms :
    HasSum M.levelTerm (𝔼 w : Word m, ∑ i, M.budgetTerm w i) := by
  let v (w : Word m) (i : Fin m) (l : ℕ) := (1/2:ℝ)^l *
    (overlapCoefficient/2*(M.detection w i (!(w i)) l)^2 -
      matchCoefficient/2*(M.detection w i (!(w i)) l+M.detection w i (w i) l)-5*M.detection w i (w i) l)
  have hwi (w : Word m) (i : Fin m) : HasSum (v w i) (M.budgetTerm w i) := by
    have h (b : Bool) := (Dyadic.summable_mass (fun l => (M.detection_unit w i b l).1)
      (fun l => (M.detection_unit w i b l).2)).hasSum
    have hs := (Dyadic.summable_mass (p := fun l => (M.detection w i (!(w i)) l)^2)
      (fun l => sq_nonneg _) (fun l => pow_le_one₀ (M.detection_unit w i _ l).1 (M.detection_unit w i _ l).2)).hasSum
    apply (((hs.mul_left (overlapCoefficient/2)).sub (((h (!(w i))).add (h (w i))).mul_left (matchCoefficient/2))).sub
      ((h (w i)).mul_left 5)).congr_fun
    intro l
    dsimp [v]
    ring
  have hsum := (hasSum_sum (s := univ) (fun w _ => hasSum_sum (s := univ) (fun i _ => hwi w i))).div_const
    (Fintype.card (Word m) : ℝ)
  rw [Fintype.expect_eq_sum_div_card]
  apply hsum.congr_fun
  intro l
  simp only [levelTerm,v,held,trained,bothHeld,Fintype.expect_eq_sum_div_card, mul_sub,
    mul_add,sum_sub_distrib,sum_add_distrib,←mul_sum]
  ring

theorem treeBudget_bound (hd : 0 < d) :
    (𝔼 w : Word m, ∑ i, M.budgetTerm w i) ≤ leafCap d D₀ p := by
  have ht (l : ℕ) : M.trained l ≤ m := by
    apply (expect_le_expect (s := univ) (g := fun _ => (m:ℝ)) _).trans_eq (by simp)
    intro w _
    exact (sum_le_sum (s := univ) (fun i _ => (M.detection_unit w i (w i) l).2)).trans_eq (by simp)
  have hfinite (l : ℕ) : ∑ j ∈ range l, M.levelTerm j ≤ leafCap d D₀ p + (1/2:ℝ)^l*(5*m) := by
    have hp := mul_le_mul_of_nonneg_left (M.mean_lower hd l) (by positivity : 0 ≤ (1/2:ℝ)^l)
    have hq := mul_le_mul_of_nonneg_left (ht l) (by positivity : 0 ≤ (1/2:ℝ)^l)
    linarith only [M.finite_tree_budget hd l,hp,hq]
  have hzero := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).mul_const (5*(m:ℝ))
  have hlim := (tendsto_const_nhds (x := leafCap d D₀ p)).add hzero
  simpa using le_of_tendsto_of_tendsto M.limit_budgetTerms.tendsto_sum_nat hlim (Eventually.of_forall hfinite)

end ProbeModel

theorem treeBudget {d D₀ p : ℕ} (hd : 0 < d) : TreeBudget d D₀ p :=
  ⟨ProbeModel.leafCap d D₀ p, fun _ _ M => M.treeBudget_bound hd⟩

end
end QSat
