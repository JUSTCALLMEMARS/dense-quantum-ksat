import QSat.Node
import QSat.SplitTables
import QSat.Comparison
import QSat.RootEntropy
import QSat.SharpPotential

/-! # Fixed-identity transcript bounds and the cancellation between parent and children (§4.2–4.3) -/
namespace QSat
open Finset Real Evaluation
open scoped Classical BigOperators
noncomputable section
variable {m d p D₀ r h : ℕ}

structure Transcript (C : Word m → Finset (Fin m)) where
  code : Word m → Finset (Word m)
  fibre : ∀ w, classOf code w = code w
  certifies : ∀ w v, code w = code v → C w = C v ∧ ∀ i ∈ C w, w i = v i

namespace Transcript
variable {C : Word m → Finset (Fin m)} (R : Transcript C)

private def representative (T : Finset (Word m)) : Word m :=
  if h : ∃ w, R.code w = T then h.choose else fun _ => false
private theorem representative_spec (w : Word m) : R.code (R.representative (R.code w)) = R.code w := by
  simp only [representative,dif_pos (show ∃ v, R.code v = R.code w from ⟨w,rfl⟩)]
  exact (show ∃ v, R.code v = R.code w from ⟨w,rfl⟩).choose_spec
def markedRecord : MarkedRecord m (Finset (Word m)) where
  record := R.code
  marked T := C (R.representative T)
  value T := R.representative T
  correct w i hi := (R.certifies _ w (R.representative_spec w)).2 i hi

@[simp] theorem marked_at (w : Word m) : R.markedRecord.marked (R.code w) = C w :=
  (R.certifies _ w (R.representative_spec w)).1
@[simp] theorem marked_record (w : Word m) : R.markedRecord.record w = R.code w := rfl

theorem code_nonempty (w : Word m) : (R.code w).Nonempty := by
  rw [← R.fibre]
  exact ⟨w,(mem_classOf _ _ _).2 rfl⟩

end Transcript

namespace ProbeModel
variable (M : ProbeModel m d p D₀ r)
abbrev deg (d D₀ : ℕ) := Dyadic.K * (d * max 1 D₀)
def rho (d D₀ : ℕ) := exp (-(0.01:ℝ)/(deg d D₀))
theorem rho_spec (hd : 0 < d) :
    0 < rho d D₀ ∧ rho d D₀ < 1 ∧ ((deg d D₀:ℕ):ℝ) * log (1/rho d D₀) = 0.01 := by
  have hdeg : (0:ℝ) < (deg d D₀:ℕ) := by
    unfold deg Dyadic.K
    have : (0:ℝ) < d := by exact_mod_cast hd
    positivity
  refine ⟨exp_pos _, exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hdeg), ?_⟩
  rw [rho,one_div,Real.log_inv,Real.log_exp]
  field_simp

def marked (x : Draw r h) := Node.marks (fun i b w => M.hits x w i b)
def trainMarks (x : Draw r h) (w : Word m) := univ.filter fun i => M.hits x w i (w i)
def trainCost (x : Draw r h) := 𝔼 w : Word m, ((M.trainMarks x w).card:ℝ)
def markedCount (x : Draw r h) := 𝔼 w : Word m, ((M.marked x w).card:ℝ)
def intersectionCount (x y : Draw r h) := 𝔼 w : Word m, ((M.marked x w ∩ M.marked y w).card:ℝ)

private theorem parent_includes (x y : Draw r h) (w : Word m) :
    M.marked x w ∪ M.marked y w ⊆ M.marked (mergeDraw x y) w := by
  intro i hi
  simp only [marked,Node.marks,mem_filter,mem_univ,true_and,Node.detected,mem_union] at hi ⊢
  rcases hi with ((ha|ha)|(ha|ha))
  · exact Or.inl (M.hits_parent _ _ _ _ _ (Or.inl ha))
  · exact Or.inr (M.hits_parent _ _ _ _ _ (Or.inl ha))
  · exact Or.inl (M.hits_parent _ _ _ _ _ (Or.inr ha))
  · exact Or.inr (M.hits_parent _ _ _ _ _ (Or.inr ha))

private def certified {X : Type*} [Fintype X] (x : Draw r h) (Z : Word m → X)
    (C : X → Finset (Fin m)) (hin : ∀ w, C (Z w) ⊆ M.marked x w)
    (hbits : ∀ w v, Z w = Z v → ∀ i ∈ C (Z w), w i = v i) : Transcript (M.marked x) where
  code := Node.output _ (M.hits_algebraic x) Z C
  fibre := fun w => classOf_class _ w
  certifies := fun _ _ he => Node.output_certifies _ (M.hits_algebraic x) Z C hin hbits he

def leafTranscript (x : Draw r 1) : Transcript (M.marked x) :=
  M.certified x (fun _ => ()) (fun _ => ∅) (fun _ => empty_subset _) (by simp)

private def source {x y : Draw r h} (L : Transcript (M.marked x)) (R : Transcript (M.marked y)) (w : Word m) :=
  (L.code w,R.code w)
private def oldMarks {x y : Draw r h} (L : Transcript (M.marked x)) (R : Transcript (M.marked y))
    (z : Finset (Word m) × Finset (Word m)) := L.markedRecord.marked z.1 ∪ R.markedRecord.marked z.2

def parentTranscript (x y : Draw r h) (L : Transcript (M.marked x)) (R : Transcript (M.marked y)) :
    Transcript (M.marked (mergeDraw x y)) :=
  M.certified _ (M.source L R) (M.oldMarks L R)
    (fun w => by simpa [source,oldMarks] using M.parent_includes x y w) (by
      intro w v he i hi
      obtain ⟨hl,hr⟩ := Prod.mk_inj.mp he
      simp only [source,oldMarks,Transcript.marked_at,mem_union] at hi
      exact hi.elim (fun h => (L.certifies w v hl).2 i h) (fun h => (R.certifies w v hr).2 i h))

def score (x : Draw r h) (T : Transcript (M.marked x)) :=
  ((Law.uniform (Word m)).map T.code).entropy + (𝔼 w, logWeight (M.nodeFeatures x) (rho d D₀) (T.code w)) -
    0.02 * M.markedCount x

theorem score_lower (hd : 0 < d) (x : Draw r h) (T : Transcript (M.marked x)) :
    overlapCoefficient * M.markedCount x ≤ M.score x T := by
  obtain ⟨hp,hq,_⟩ := rho_spec (D₀ := D₀) hd
  have hpot : 0 ≤ 𝔼 w : Word m, logWeight (M.nodeFeatures x) (rho d D₀) (T.code w) :=
    expect_nonneg (fun w _ => log_nonneg (one_le_weight _ hp.le hq (T.code_nonempty w)))
  have hEnt : log 2 * M.markedCount x ≤ ((Law.uniform (Word m)).map T.code).entropy := by
    have h := T.markedRecord.root_entropy
    rw [show T.markedRecord.record = T.code from rfl] at h
    simpa only [markedCount,Transcript.marked_at] using h
  unfold score overlapCoefficient
  linarith only [hpot,hEnt]

def leafCap (d D₀ p : ℕ) := ((Dyadic.K * p : ℕ) : ℝ) * log (1/(1 - rho d D₀))

theorem leaf_bound (hd : 0 < d) (x : Draw r 1) : M.score x (M.leafTranscript x) ≤ leafCap d D₀ p + 5*M.trainCost x := by
  obtain ⟨hp,hq,hD⟩ := rho_spec (D₀ := D₀) hd
  have hb := Node.budget _ (M.hits_algebraic x) (fun _ => ()) (fun _ => ∅) (rho d D₀) hp hq hD
  change ((Law.uniform _).map (M.leafTranscript x).code).entropy +
    (𝔼 w, logWeight (M.nodeFeatures x) (rho d D₀) ((M.leafTranscript x).code w)) ≤ _ at hb
  have hc (w : Word m) : classOf (fun _ : Word m => ()) w = univ := by ext; simp
  have hl : logWeight (M.nodeFeatures x) (rho d D₀) univ ≤ leafCap d D₀ p := by
    have hcap := log_le_log (weight_pos _ hp hq univ_nonempty)
      (dimension_bound (M.nodeFeatures x) univ hp hq)
    simpa [logWeight,leafCap,NodeVars,Real.log_pow] using hcap
  have hz : ((Law.uniform (Word m)).map (fun _ => ())).entropy = 0 := by
    rw [cell_entropy]; simp only [hc,card_univ,expect_const,univ_nonempty,sub_self]
  simp only [hz,hc,expect_const,univ_nonempty,zero_add,sdiff_empty,
    expect_add_distrib,mean_scale] at hb
  change _ + _ ≤ logWeight (M.nodeFeatures x) (rho d D₀) univ + (0.02*M.markedCount x + 5*M.trainCost x) at hb
  unfold score
  linarith only [hb,hl]

theorem parent_bound (hd : 0 < d) (x y : Draw r h) (L : Transcript (M.marked x)) (R : Transcript (M.marked y)) :
    M.score (mergeDraw x y) (M.parentTranscript x y L R) ≤
      M.score x L + M.score y R - overlapCoefficient*M.intersectionCount x y +
        matchCoefficient*M.markedCount y + 5*M.trainCost (mergeDraw x y) := by
  let z := mergeDraw x y
  let Z := M.source L R
  let old := M.oldMarks L R
  let T := M.parentTranscript x y L R
  let ρ := rho d D₀
  obtain ⟨hp,hq,hD⟩ := rho_spec (D₀ := D₀) hd
  have hb := Node.budget _ (M.hits_algebraic z) Z old ρ hp hq hD
  change ((Law.uniform _).map T.code).entropy + (𝔼 w, logWeight (M.nodeFeatures z) ρ (T.code w)) ≤ _ at hb
  have hj (w : Word m) : logWeight (M.nodeFeatures z) ρ (classOf Z w) ≤
      logWeight (M.nodeFeatures x) ρ (L.code w) + logWeight (M.nodeFeatures y) ρ (R.code w) := by
    let B := classOf Z w
    have hne : B.Nonempty := ⟨w,(mem_classOf _ _ _).2 rfl⟩
    have hleft : B ⊆ L.code w := by
      rw [←L.fibre w]; intro v hv; exact (mem_classOf _ _ _).2 (congrArg Prod.fst ((mem_classOf _ _ _).1 hv))
    have hright : B ⊆ R.code w := by
      rw [←R.fibre w]; intro v hv; exact (mem_classOf _ _ _).2 (congrArg Prod.snd ((mem_classOf _ _ _).1 hv))
    have hlog := log_le_log (weight_pos _ hp hq hne) (M.parent_weight x y B hp hq)
    rw [log_mul (weight_pos _ hp hq hne).ne' (weight_pos _ hp hq hne).ne'] at hlog
    exact hlog.trans (add_le_add (logWeight_mono _ hp hq hleft) (logWeight_mono _ hp hq hright))
  have hj' := expect_le_expect (s := univ) (fun w _ => hj w)
  have hn (w : Word m) : ((M.marked z w \ old (Z w)).card:ℝ) =
      (M.marked z w).card - (M.marked x w).card - (M.marked y w).card + (M.marked x w ∩ M.marked y w).card := by
    simp only [old,Z,oldMarks,source,Transcript.marked_at]
    have h₁ := card_sdiff_add_card_eq_card (M.parent_includes x y w)
    have h₂ := card_union_add_card_inter (M.marked x w) (M.marked y w)
    exact_mod_cast (show (((M.marked z w \ (M.marked x w ∪ M.marked y w)).card:ℤ)) =
      (M.marked z w).card - (M.marked x w).card - (M.marked y w).card + (M.marked x w ∩ M.marked y w).card by dsimp only [z]; omega)
  have hmi := L.markedRecord.sibling_information R.markedRecord
  simp only [Transcript.marked_record,Transcript.marked_at] at hmi
  change log 2*M.intersectionCount x y - log (3/2)*M.markedCount y ≤
    ((Law.uniform _).map L.code).entropy + ((Law.uniform _).map R.code).entropy - ((Law.uniform _).map Z).entropy at hmi
  change _ + _ ≤ _ + _ + (𝔼 w, (0.02*((M.marked z w \ old (Z w)).card:ℝ) + 5*((M.trainMarks z w).card:ℝ))) at hb
  simp only [hn,expect_add_distrib,mean_scale,expect_sub_distrib] at hb hj'
  change M.score z T ≤ M.score x L + M.score y R - overlapCoefficient*M.intersectionCount x y +
    matchCoefficient*M.markedCount y + 5*M.trainCost z
  dsimp only [ρ] at hb hj'
  unfold score markedCount intersectionCount trainCost overlapCoefficient matchCoefficient at *
  linarith only [hb,hj',hmi]

end ProbeModel
end
end QSat
