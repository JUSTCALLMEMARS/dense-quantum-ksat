import QSat.Tables
import QSat.Joint
import QSat.Potential

/-! # The two child tables of a node and their joint feature space -/
namespace QSat
open Finset MvPolynomial Real
open scoped Classical BigOperators
noncomputable section
namespace ProbeModel
variable {m d p D₀ r h : ℕ} (M : ProbeModel m d p D₀ r)

def leftDraw (x : Draw r (h+h)) : Draw r h := fun j i => x j (i.castAdd h)
def rightDraw (x : Draw r (h+h)) : Draw r h := fun j i => x j (i.natAdd h)
def mergeDraw (x y : Draw r h) : Draw r (h+h) := fun j => Fin.append (x j) (y j)

@[simp] theorem left_merge (x y : Draw r h) : leftDraw (mergeDraw x y) = x := by
  funext j i
  simp [leftDraw,mergeDraw]
@[simp] theorem right_merge (x y : Draw r h) : rightDraw (mergeDraw x y) = y := by
  funext j i
  exact Fin.append_right _ _ _
@[simp] theorem merge_parts (z : Draw r (h+h)) : mergeDraw (leftDraw z) (rightDraw z) = z := by
  funext j i
  induction i using Fin.addCases <;> simp only [mergeDraw,leftDraw,rightDraw,Fin.append_left,Fin.append_right]

def mergeEquiv : Draw r h × Draw r h ≃ Draw r (h+h) where
  toFun z := mergeDraw z.1 z.2
  invFun z := (leftDraw z,rightDraw z)
  left_inv _ := by simp
  right_inv _ := merge_parts _

theorem nodeLaw_merge (F : Draw r (h+h) → ℝ) :
    (M.nodeLaw (h+h)).mean F =
      (M.nodeLaw h).mean (fun x => (M.nodeLaw h).mean (fun y => F (mergeDraw x y))) := by
  unfold Law.mean
  rw [← (mergeEquiv (r := r) (h := h)).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  have hp (j : Fin Dyadic.K) :
      (∏ i, M.law.mass (mergeDraw x y j i)) = (∏ i, M.law.mass (x j i)) * (∏ i, M.law.mass (y j i)) := by
    rw [Fin.prod_univ_add]
    simp only [mergeDraw,Fin.append_left,Fin.append_right]
  simp only [mergeEquiv,nodeLaw,Law.power,hp,prod_mul_distrib,Equiv.coe_fn_mk,mul_assoc]

private theorem bigger_common_left (H : Fin r → RankTrials.Space d) (x y : Draw r h) (j : Fin Dyadic.K) :
    RankTrials.common H (mergeDraw x y j) ≤ RankTrials.common H (x j) := by
  apply le_iInf
  intro i
  exact iInf_le_of_le (i.castAdd h) (by simp [mergeDraw])
private theorem bigger_common_right (H : Fin r → RankTrials.Space d) (x y : Draw r h) (j : Fin Dyadic.K) :
    RankTrials.common H (mergeDraw x y j) ≤ RankTrials.common H (y j) := by
  apply le_iInf
  intro i
  exact iInf_le_of_le (i.natAdd h) (by simp only [mergeDraw,Fin.append_right]; exact le_rfl)

theorem hits_parent (x y : Draw r h) (w : Word m) (i : Fin m) (b : Bool) :
    M.hits x w i b ∨ M.hits y w i b → M.hits (mergeDraw x y) w i b := by
  rintro (hx | hy) j
  · exact le_antisymm ((bigger_common_left _ _ _ _).trans_eq (hx j)) bot_le
  · exact le_antisymm ((bigger_common_right _ _ _ _).trans_eq (hy j)) bot_le

private def splitVar (v : NodeVars p (h+h)) : NodeVars p h ⊕ NodeVars p h :=
  Fin.addCases (fun i => Sum.inl (v.1,i,v.2.2)) (fun i => Sum.inr (v.1,i,v.2.2)) v.2.1

theorem parent_weight (x y : Draw r h) (T : Finset (Word m)) {ρ : ℝ} (hp : 0 < ρ) (hq : ρ < 1) :
    Evaluation.weight (M.nodeFeatures (mergeDraw x y)) ρ T ≤
      Evaluation.weight (M.nodeFeatures x) ρ T * Evaluation.weight (M.nodeFeatures y) ρ T := by
  let U := M.nodeFeatures (mergeDraw x y)
  let V (w : Word m) := Sum.elim (M.nodeFeatures x w) (M.nodeFeatures y w)
  have he (w : Word m) : V w ∘ splitVar = U w := by
    funext v
    obtain ⟨j,i,c⟩ := v
    induction i using Fin.addCases <;>
      simp only [U,V,splitVar,nodeFeatures,mergeDraw,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,
        Fin.append_left,Fin.append_right,Sum.elim_inl,Sum.elim_inr]
  have hr (l : ℕ) : Evaluation.rank U T l ≤ Evaluation.rank V T l := by
    apply Submodule.finrank_mono
    rintro v ⟨P,hP,hv⟩
    refine ⟨rename splitVar P,(totalDegree_rename_le ..).trans hP,fun w => ?_⟩
    simpa [eval_rename,he] using hv w
  apply le_trans _ (Evaluation.lemma4 (M.nodeFeatures x) (M.nodeFeatures y) T hp hq)
  change Evaluation.weight U ρ T ≤ Evaluation.weight V ρ T
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hq.le)
  exact (Evaluation.summable_rank U hp.le hq T).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (by exact_mod_cast hr j) (pow_nonneg hp.le j))
    (Evaluation.summable_rank V hp.le hq T)

end ProbeModel
end
end QSat
