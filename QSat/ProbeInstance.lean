import QSat.ConditionalRows
import QSat.ProbeLaw
import QSat.RankTrials

/-! # Realization of every center by the same probe feature (§5.2) -/
namespace QSat
open Finset MvPolynomial
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {s d m : ℕ}
namespace ConditionalRows

private def branchRows (Φ : Instance V (s+1) d) (a : V) (y : Fin s → V) (σ : Fin s → Bool) :
    List (Fin d → MvPolynomial (Fin (featureCount s d)) ℂ) :=
  let x := Fin.cons a y
  if Function.Injective x then
    univ.toList.map (fun γ c => selector σ * row Φ x vectorVar γ c)
  else []

def tests (Φ : Instance V (s+1) d) (a : V) (choose : (Fin s → Bool) → Fin s → V) :=
  (univ : Finset (Fin s → Bool)).toList.flatMap fun σ => branchRows Φ a (choose σ) σ

theorem tests_degree (Φ : Instance V (s+1) d) (a : V) (choose : (Fin s → Bool) → Fin s → V)
    (r) (hr : r ∈ tests Φ a choose) (c : Fin d) : (r c).totalDegree ≤ 1+s+s := by
  obtain ⟨σ,_,hr⟩ := List.mem_flatMap.mp hr
  simp only [branchRows] at hr
  split at hr
  · obtain ⟨γ,_,rfl⟩ := List.mem_map.mp hr
    exact (totalDegree_mul ..).trans (Nat.add_le_add (selector_degree σ) (row_degree ..))
  · simp at hr

/-- A failure of the polynomial row list is precisely the flagged projector
failure after replacing the center by the proposed nonzero vector. -/
theorem tests_fail (Φ : Instance V (s+1) d) (z : Assignment V d) (a : V) (u : State d)
    (choose : (Fin s → Bool) → Fin s → V) (bits : Fin s → Bool) (active : Prop) :
    let y := choose bits
    let f := features active bits (fun j => z (y j))
    (∃ r ∈ tests Φ a choose, ∑ c, eval f (r c) * u.val c ≠ 0) ↔
      active ∧ orderedLoss Φ (Function.update z a u) (Fin.cons a y) = 1 := by
  intro y f
  let x : Fin (s+1) → V := Fin.cons a y
  let z' := Function.update z a u
  have hcenter : z' (x 0) = u := by simp [z',x]
  have hrow (hi : Function.Injective x) (γ : orderedSupport x → Fin d) :
      ∑ c, eval f (row Φ x vectorVar γ c) * u.val c =
        Φ.projector _ (tensor fun v : orderedSupport x => (z' v).val) γ := by
    rw [← row_eval Φ x hi vectorVar f z' _ γ, hcenter]
    intro j c
    have hne : x j.succ ≠ a := by
      change x j.succ ≠ x 0
      exact fun h => Fin.succ_ne_zero j (hi h)
    have hy : y j ≠ a := hne
    simp only [f,feature_vector,z',x,Fin.cons_succ,Function.update_of_ne hy]
  have hfail (hi : Function.Injective x) :
      orderedLoss Φ z' x = 1 ↔ ∃ γ, Φ.projector _ (tensor fun v : orderedSupport x => (z' v).val) γ ≠ 0 := by
    have hcard : (orderedSupport x).card = s+1 := by simp [orderedSupport,card_image_of_injective _ hi]
    simp only [orderedLoss,hcard,true_and,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
    change ¬Φ.projector _ (tensor _) = 0 ↔ _
    constructor
    · contrapose!
      intro h
      ext γ
      exact h γ
    · rintro ⟨γ,h⟩ he
      exact h (congrArg (fun v : Ket (orderedSupport x) d => v γ) he)
  constructor
  · rintro ⟨r,hr,hv⟩
    obtain ⟨σ,_,hr⟩ := List.mem_flatMap.mp hr
    simp only [branchRows] at hr
    split at hr
    next hi =>
      obtain ⟨γ,_,rfl⟩ := List.mem_map.mp hr
      simp only [map_mul, mul_assoc, ← mul_sum] at hv
      change eval f (selector σ) * _ ≠ 0 at hv
      have hsel : active ∧ bits = σ := by
        by_contra h
        simp [f,selector_eval, h] at hv
      obtain ⟨ha,rfl⟩ := hsel
      refine ⟨ha, (hfail hi).2 ⟨γ, ?_⟩⟩
      have hs : eval f (selector bits) = 1 := by simp [f,selector_eval,ha]
      rw [hs,one_mul] at hv
      exact (hrow hi γ) ▸ hv
    next => simp at hr
  · rintro ⟨ha,hl⟩
    have hi : Function.Injective x := by
      by_contra hn
      have h := orderedLoss_repeat Φ z' hn
      change orderedLoss Φ z' x = 1 at hl
      linarith
    obtain ⟨γ,hγ⟩ := (hfail hi).1 hl
    refine ⟨fun c => selector bits * row Φ x vectorVar γ c,
      List.mem_flatMap.mpr ⟨bits,by simp,?_⟩, ?_⟩
    · unfold branchRows
      rw [if_pos hi]
      exact List.mem_map.mpr ⟨γ,by simp,rfl⟩
    · simpa only [map_mul, show eval f (selector bits) = 1 by simp [f,selector_eval,ha],
        one_mul,hrow hi γ] using hγ

end ConditionalRows

namespace External
open ConditionalRows
abbrev Candidates (m : ℕ) (V : Type*) := Fin m → Bool → V

def selected (Z : Candidates m V) (w : Word m) (i : Fin m) := Z i (w i)
def bits (id : Ids m s V) (w : Word m) (j : Fin s) : Bool := (id j).elim w (fun _ => false)
def chooseVertices (Z : Candidates m V) (id : Ids m s V) (σ : Fin s → Bool) (j : Fin s) : V :=
  (id j).elim (fun i => Z i (σ j)) idfun
where idfun (v : V) := v

omit [Fintype V] [DecidableEq V] in
theorem choose_actual (Z : Candidates m V) (a : Ids m s V) (w : Word m) :
    chooseVertices Z a (bits a w) = actual (selected Z w) ∘ a := by
  funext j
  cases h : a j <;> simp [chooseVertices,bits,actual,selected,h,chooseVertices.idfun]

def active (Φ : Instance V (s+1) d) (Z : Candidates m V) (w : Word m) :=
  (topPart Φ).Accepts (univ.image (selected Z w))

def asProbe (Φ : Instance V (s+1) d) (Z : Candidates m V) (z : Word m → Assignment V d)
    (P : Law (Ids m s V)) : ProbeModel m d (featureCount s d) (1+s+s) (Fintype.card (Ids m s V)) where
  law := P.map (Fintype.equivFin _)
  feature i w :=
    let a := (Fintype.equivFin (Ids m s V)).symm i
    features (active Φ Z w) (bits a w) (fun j => z w (chooseVertices Z a (bits a w) j))
  rows i j id := tests Φ (Z i j) (chooseVertices Z ((Fintype.equivFin _).symm id))
  degree_le _ _ _ _ hr c := tests_degree _ _ _ _ hr c

theorem asProbe_loss [Nonempty V] (Φ : Instance V (s+1) d) (hm : 0 < m)
    (Z : Candidates m V) (z : Word m → Assignment V d) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (w : Word m) (i : Fin m) (b : Bool) (u : State d) :
    let P := (slotLaw hm t ht ht').power (Fin s)
    (asProbe Φ Z z P).loss w i b u = (if active Φ Z w then 1 else 0) *
      siteLoss Φ (mixture (empirical (selected Z w)) (uniformMass V) t) (Function.update (z w) (Z i b) u) (Z i b) := by
  classical
  intro P
  let M := asProbe Φ Z z P
  rw [ProbeModel.loss_mean]
  change (P.map (Fintype.equivFin _)).mean _ = _
  rw [Law.map_mean]
  have hf (a : Ids m s V) :
      M.fails w i b u (Fintype.equivFin _ a) ↔ active Φ Z w ∧
        orderedLoss Φ (Function.update (z w) (Z i b) u) (Fin.cons (Z i b) (actual (selected Z w) ∘ a)) = 1 := by
    simpa only [M,asProbe,ProbeModel.fails,Equiv.symm_apply_apply,← choose_actual Z a w] using
      tests_fail Φ (z w) (Z i b) u (chooseVertices Z a) (bits a w) (active Φ Z w)
  have hvalue (a : Ids m s V) :
      (if u.val ∉ M.kernel w i b (Fintype.equivFin _ a) then (1:ℝ) else 0) =
        (if active Φ Z w then 1 else 0) * orderedLoss Φ (Function.update (z w) (Z i b) u)
          (Fin.cons (Z i b) (actual (selected Z w) ∘ a)) := by
    simp only [← M.fails_iff, hf]
    unfold orderedLoss
    split_ifs <;> simp_all
  change P.mean (fun a => if u.val ∉ M.kernel w i b (Fintype.equivFin _ a) then 1 else 0) = _
  simp_rw [hvalue]
  rw [Law.mean_mul]
  exact congrArg _ (mean_external hm ht ht' (selected Z w)
    (fun y : Fin s → V => orderedLoss Φ (Function.update (z w) (Z i b) u) (Fin.cons (Z i b) y)))

end External
end
end QSat
