import QSat.ProbeLaw
import QSat.Scales
import QSat.ConditionalRows
import QSat.RankPolynomial

/-! # Independent tables and the polynomial at each node (§§4.1, 4.4) -/
namespace QSat
open Finset MvPolynomial
open scoped Classical BigOperators
noncomputable section
namespace Law
variable {X : Type*} [Fintype X]

theorem power_prod_mean {J : Type*} [Fintype J] [DecidableEq J] (P : Law X) (F : J → X → ℝ) :
    (P.power J).mean (fun x => ∏ j, F j (x j)) = ∏ j, P.mean (F j) := by
  simp only [mean,power,←prod_mul_distrib, Fintype.prod_sum]

theorem power_cons (P : Law X) (h : ℕ) (F : (Fin (h+1) → X) → ℝ) :
    (P.power (Fin (h+1))).mean F = P.mean (fun a => (P.power (Fin h)).mean (fun y => F (Fin.cons a y))) := by
  unfold mean
  rw [← (Fin.consEquiv (fun _ : Fin (h+1) => X)).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  change (∏ i, P.mass (Fin.cons (α := fun _ => X) a y i)) * F (Fin.cons a y) = _
  rw [Fin.prod_univ_succ]
  simp [power,mul_assoc]

end Law

namespace RankTrials
variable {d r : ℕ} (P : Law (Fin r)) (H : Fin r → Space d)

def common {h : ℕ} (x : Fin h → Fin r) := ⨅ j, H (x j)

theorem common_cons {h : ℕ} (a : Fin r) (x : Fin h → Fin r) :
    common H (Fin.cons a x) = H a ⊓ common H x := by
  ext v
  simp [common,Submodule.mem_iInf,Fin.forall_fin_succ]

theorem run_eq_mean (F : Space d → ℝ) (h : ℕ) (U : Space d) :
    run P H F h U = (P.power (Fin h)).mean (fun x => F (U ⊓ common H x)) := by
  induction h generalizing U with
  | zero => simp [run,common,Law.mean,Law.power]
  | succ h ih =>
    rw [run,Law.power_cons]
    simp_rw [ih,common_cons,inf_assoc]

theorem full_probability (h : ℕ) :
    ((P.power (Fin h)).mean (fun x => if common H x = ⊥ then 1 else 0)) = 1 - q P H h ⊤ := by
  rw [q, run_eq_mean]
  let L := P.power (Fin h)
  change L.mean _ = 1 - L.mean _
  have he (x : Fin h → Fin r) :
      (if common H x = ⊥ then (1:ℝ) else 0) + deficient (⊤ ⊓ common H x) = 1 := by
    by_cases hx : common H x = ⊥ <;> simp [hx,deficient]
  have hh := L.mean_add (fun x => if common H x = ⊥ then 1 else 0) (fun x => deficient (⊤ ⊓ common H x))
  simp only [he,L.mean_const] at hh
  linarith

end RankTrials

namespace ProbeModel
variable {m d p D₀ r : ℕ} (M : ProbeModel m d p D₀ r)
abbrev Draw (r h : ℕ) := Fin Dyadic.K → Fin h → Fin r
abbrev NodeVars (p h : ℕ) := Fin Dyadic.K × Fin h × Fin p

def nodeLaw (h : ℕ) : Law (Draw r h) := (M.law.power (Fin h)).power (Fin Dyadic.K)
def nodeFeatures {h : ℕ} (x : Draw r h) (w : Word m) (v : NodeVars p h) : ℂ :=
  M.feature (x v.1 v.2.1) w v.2.2
def hits {h : ℕ} (x : Draw r h) (w : Word m) (i : Fin m) (b : Bool) : Prop :=
  ∀ j, RankTrials.common (M.kernel w i b) (x j) = ⊥

theorem hits_mean (l : ℕ) (w : Word m) (i : Fin m) (b : Bool) :
    (M.nodeLaw (2^l)).mean (fun x => if M.hits x w i b then 1 else 0) = M.detection w i b l := by
  let F (x : Fin (2^l) → Fin r) : ℝ := if RankTrials.common (M.kernel w i b) x = ⊥ then 1 else 0
  have hh (x : Draw r (2^l)) : (if M.hits x w i b then (1:ℝ) else 0) = ∏ j, F (x j) := by
    by_cases ht : M.hits x w i b
    · simp [F,ht,show ∀ j, RankTrials.common (M.kernel w i b) (x j) = ⊥ from ht]
    · obtain ⟨j,hj⟩ := Classical.not_forall.mp ht
      rw [if_neg ht,prod_eq_zero (mem_univ j) (show F (x j) = 0 from if_neg hj)]
  simp_rw [hh]
  unfold nodeLaw
  rw [Law.power_prod_mean]
  simp only [F, RankTrials.full_probability,prod_const,card_univ,Fintype.card_fin]
  rfl

abbrev TableRow {h : ℕ} (x : Draw r h) (i : Fin m) (b : Bool) (j : Fin Dyadic.K) :=
  (t : Fin h) × Fin (M.rows i b (x j t)).length

def tableMatrix {h : ℕ} (x : Draw r h) (i : Fin m) (b : Bool) (j : Fin Dyadic.K) :
    Matrix (M.TableRow x i b j) (Fin d) (MvPolynomial (NodeVars p h) ℂ) :=
  fun z c => rename (fun a => (j,z.1,a)) ((M.rows i b (x j z.1))[z.2] c)

private theorem table_full {h : ℕ} (x : Draw r h) (i : Fin m) (b : Bool) (j : Fin Dyadic.K) (w : Word m) :
    RankPolynomial.full (M.nodeFeatures x) (M.tableMatrix x i b j) w ↔
      RankTrials.common (M.kernel w i b) (x j) = ⊥ := by
  unfold RankPolynomial.full
  apply Iff.of_eq
  congr 1
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, RankTrials.common, Submodule.mem_iInf]
  rw [funext_iff]
  constructor
  · intro hv t row hr
    obtain ⟨i',hi',he⟩ := List.mem_iff_getElem.mp hr
    subst row
    simpa [RankPolynomial.value,tableMatrix,Matrix.mulVec,dotProduct,eval_rename,nodeFeatures,
      Function.comp_def,ProbeModel.kernel.evalRow] using hv ⟨t,⟨i',hi'⟩⟩
  · intro hv z
    simpa [RankPolynomial.value,tableMatrix,Matrix.mulVec,dotProduct,eval_rename,nodeFeatures,
      Function.comp_def,ProbeModel.kernel.evalRow] using
      hv z.1 _ (List.getElem_mem (l := M.rows i b (x j z.1)) z.2.isLt)

/-- A node's full-rank test has degree bounded independently of its height. -/
theorem hits_algebraic {h : ℕ} (x : Draw r h) (i : Fin m) (b : Bool) :
    ∃ f : MvPolynomial (NodeVars p h) ℂ, f.totalDegree ≤ Dyadic.K * (d * max 1 D₀) ∧
      ∀ w, M.hits x w i b ↔ eval (M.nodeFeatures x w) f ≠ 0 := by
  let T := M.tableMatrix x i b
  let U := M.nodeFeatures x
  let e := Fintype.equivFin (Word m)
  let g (a : Fin (Fintype.card (Word m))) := RankPolynomial.productWitness U T (e.symm a)
  have hd (j z c) : ((T j) z c).totalDegree ≤ max 1 D₀ :=
    (totalDegree_rename_le ..).trans ((M.degree_le _ _ _ _ (List.getElem_mem z.2.isLt) _).trans (le_max_right ..))
  obtain ⟨f,hf,hh⟩ := Evaluation.combine_tests U univ g (fun a => by
    simpa only [Fintype.card_fin] using RankPolynomial.product_degree U T hd (e.symm a))
  refine ⟨f,hf,fun w => ?_⟩
  rw [hh w (mem_univ w)]
  have he := RankPolynomial.detect_iff U T w
  change (∀ j, _) ↔ _ 
  simp_rw [← M.table_full x i b _ w]
  change RankPolynomial.simultaneous U T w ↔ _
  exact he.trans ⟨fun ⟨v,hv⟩ => ⟨e v,by simpa [g] using hv⟩,
    fun ⟨v,hv⟩ => ⟨e.symm v,hv⟩⟩

end ProbeModel
end
end QSat
