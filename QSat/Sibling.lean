import QSat.Information
import QSat.RankTrials

/-! # The information shared by sibling records (§4.3) -/
namespace QSat
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {m : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]

/-- A record certifies true values on its marked positions. -/
structure MarkedRecord (m : ℕ) (X : Type*) where
  record : Word m → X
  marked : X → Finset (Fin m)
  value : X → Fin m → Bool
  correct : ∀ w i, i ∈ marked (record w) → value (record w) i = w i

namespace MarkedRecord
variable (L : MarkedRecord m X) (R : MarkedRecord m Y)

private def reward (x : X) (y : Y) : ℝ :=
  if ∀ i ∈ L.marked x ∩ R.marked y, L.value x i = R.value y i then
    2 ^ (L.marked x ∩ R.marked y).card / (3/2 : ℝ)^(R.marked y).card else 0

omit [Fintype X] [Fintype Y] in
private theorem on_record (w : Word m) : L.reward R (L.record w) (R.record w) =
    2 ^ (L.marked (L.record w) ∩ R.marked (R.record w)).card / (3/2 : ℝ)^(R.marked (R.record w)).card :=
  if_pos (fun i hi => (L.correct w i (mem_inter.mp hi).1).trans (R.correct w i (mem_inter.mp hi).2).symm)

private theorem fresh_word (B : Finset (Fin m)) (v : Fin m → Bool) :
    (𝔼 w : Word m, ∏ i ∈ B, (if w i = v i then (2:ℝ) else 1)) = (3/2 : ℝ)^B.card := by
  let g (i : Fin m) (b : Bool) : ℝ := if i ∈ B then (if b = v i then 2 else 1) else 1
  have hg (i : Fin m) : ∑ b, g i b = if i ∈ B then (3:ℝ) else 2 := by
    by_cases h : i ∈ B <;> cases hv : v i <;> norm_num [g,h,hv]
  have hf (w : Word m) : ∏ i ∈ B, (if w i = v i then (2:ℝ) else 1) = ∏ i, g i (w i) := by
    simp [g,prod_ite]
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [hf]
  rw [← Fintype.prod_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hg]
  rw [prod_ite]
  simp only [filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ B),
    card_univ,Fintype.card_fin,prod_const]
  have h := card_le_univ B
  rw [div_pow,div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_assoc, ← pow_add]
  congr 2
  simpa using Nat.sub_add_cancel h

omit [Fintype X] [Fintype Y] in
private theorem independent_bound (y : Y) :
    (𝔼 w : Word m, L.reward R (L.record w) y) ≤ 1 := by
  let B := R.marked y
  let v := R.value y
  have hp : (0:ℝ) < (3/2 : ℝ)^B.card := by positivity
  have h (w : Word m) : L.reward R (L.record w) y ≤
      (∏ i ∈ B, (if w i = v i then (2:ℝ) else 1)) / (3/2:ℝ)^B.card := by
    unfold reward
    split
    next he =>
      apply div_le_div_of_nonneg_right _ hp.le
      have hs : L.marked (L.record w) ∩ R.marked y ⊆ B.filter (fun i => w i = v i) := by
        intro i hi
        exact mem_filter.mpr ⟨(mem_inter.mp hi).2, (L.correct w i (mem_inter.mp hi).1).symm.trans (he i hi)⟩
      simp only [prod_ite,prod_const,one_pow,mul_one]
      exact pow_le_pow_right₀ (by norm_num) (card_le_card hs)
    next => exact div_nonneg (prod_nonneg fun _ _ => by split <;> norm_num) hp.le
  have hh := expect_le_expect (s := univ) (fun w _ => h w)
  have he : (𝔼 w : Word m, (∏ i ∈ B, (if w i = v i then (2:ℝ) else 1)) / (3/2:ℝ)^B.card) = 1 := by
    rw [Fintype.expect_eq_sum_div_card, ← sum_div, div_right_comm, ← Fintype.expect_eq_sum_div_card,
      fresh_word,div_self hp.ne']
  exact hh.trans_eq he

/-- Equation (4.4). The records may depend arbitrarily on the full word. -/
theorem sibling_information :
    log 2 * (𝔼 w : Word m, ((L.marked (L.record w) ∩ R.marked (R.record w)).card : ℝ)) -
      log (3/2) * (𝔼 w : Word m, ((R.marked (R.record w)).card : ℝ)) ≤
        (Law.uniform (Word m)).mutualInformation L.record R.record := by
  let P := Law.uniform (Word m)
  let J := P.map (fun w => (L.record w,R.record w))
  let Q := (P.map L.record).independent (P.map R.record)
  let f (p : X × Y) := L.reward R p.1 p.2
  have nonneg (p : X × Y) : 0 ≤ f p := by unfold f reward; split <;> positivity
  have on_supp (p : X × Y) (hp : 0 < J.mass p) : 0 < f p := by
    obtain ⟨w,_,rfl⟩ := (P.map_support _ p).mp hp
    dsimp only [f]
    rw [on_record]
    positivity
  have hQ : Q.mean f ≤ 1 := by
    dsimp only [Q]
    rw [Law.independent_mean, Law.map_mean]
    simp_rw [Law.map_mean]
    apply (P.mean_mono (g := fun _ => 1) _).trans_eq (P.mean_const 1)
    intro w
    simpa [P, Law.uniform_mean,f] using (L.independent_bound R (R.record w))
  have hpQ : 0 < Q.mean f := by
    let w : Word m := fun _ => false
    let p := (L.record w,R.record w)
    have hw : 0 < P.mass w := by dsimp [P,Law.uniform]; positivity
    have hmass : 0 < Q.mass p := mul_pos (hw.trans_le (P.mass_le_image _ _)) (hw.trans_le (P.mass_le_image _ _))
    have hp : 0 < f p := on_supp p (hw.trans_le (P.mass_le_image _ _))
    exact (mul_pos hmass hp).trans_le (single_le_sum (f := fun p => Q.mass p*f p)
      (fun p _ => mul_nonneg (Q.nonneg _) (nonneg p)) (mem_univ p))
  have hkl := Law.lemma2 J Q f nonneg on_supp hpQ
  change _ ≤ (P.map _).relativeEntropy ((P.map L.record).independent (P.map R.record)) at hkl
  rw [← Law.mutual_eq_KL] at hkl
  have hreal : J.mean (fun p => log (f p)) - log (Q.mean f) ≤ P.mutualInformation L.record R.record :=
    by exact_mod_cast hkl
  have hlog := Real.log_nonpos hpQ.le hQ
  have hfinal : J.mean (fun x => log (f x)) ≤ P.mutualInformation L.record R.record := by linarith
  apply le_trans _ hfinal
  apply le_of_eq
  dsimp only [J,P,f]
  rw [Law.map_mean, Law.uniform_mean]
  have he (a b : ℕ) : log ((2:ℝ)^a / (3/2:ℝ)^b) = a*log 2 - b*log (3/2) := by
    rw [log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  simp_rw [on_record, he]
  simp only [Fintype.expect_eq_sum_div_card,sum_sub_distrib,← sum_mul]
  ring

end MarkedRecord
end
end QSat
