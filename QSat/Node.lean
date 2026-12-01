import QSat.Fibres
import QSat.Tables

/-! # The actual transcript at a tree node (§§4.1–4.2) -/
namespace QSat
open Finset Real
open Evaluation
open scoped Classical BigOperators
noncomputable section
namespace Node
variable {m D : ℕ} {σ : Type*} {u : Word m → σ → ℂ}
variable (hit : Fin m → Bool → Word m → Prop)
variable (alg : ∀ i b, Algebraic u D (hit i b))

def detected (w : Word m) (i : Fin m) := hit i false w ∨ hit i true w
def marks (w : Word m) := univ.filter (detected hit w)

def step (i : Fin m) (P : Protocol u D) : Protocol u D :=
  .test (hit i false) (alg i false)
    (.test (hit i true) (alg i true) P (.correct (fun w => w i = true) P P))
    (.correct (fun w => w i = false) P P)

def program (C : Finset (Fin m)) : List (Fin m) → Protocol u D
  | [] => .stop
  | i :: l =>
    let next := program C l
    if i ∈ C then next else step hit alg i next

private theorem step_agrees (i : Fin m) (P : Protocol u D) (w v : Word m)
    (he : (step hit alg i P).trace w = (step hit alg i P).trace v) :
    P.trace w = P.trace v ∧ (detected hit w i ↔ detected hit v i) ∧ (detected hit w i → w i = v i) := by
  unfold step at he
  by_cases hw : hit i false w <;> by_cases hv : hit i false v <;>
    simp [Protocol.trace,hw,hv] at he
  all_goals
    by_cases hwt : hit i true w <;> by_cases hvt : hit i true v <;>
      cases hw' : w i <;> cases hv' : v i <;>
      simp_all [detected]

theorem program_agrees (C : Finset (Fin m)) (l : List (Fin m)) (w v : Word m)
    (he : (program hit alg C l).trace w = (program hit alg C l).trace v) :
    ∀ i ∈ l, i ∉ C → ((detected hit w i ↔ detected hit v i) ∧ (detected hit w i → w i = v i)) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases hi : i ∈ C
    · simp only [program,if_pos hi] at he
      intro j hj hj'
      exact ih he j (by rcases List.mem_cons.mp hj with rfl | h; exact (hj' hi).elim; exact h) hj'
    · simp only [program,if_neg hi] at he
      obtain ⟨ht,hb,hv⟩ := step_agrees hit alg i _ w v he
      intro j hj hj'
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨hb,hv⟩
      · exact ih ht _ hj hj'

private theorem step_cost (ρ : ℝ) (hρ : (D:ℝ)*log (1/ρ) = 0.01) (i : Fin m) (P : Protocol u D) (w : Word m) :
    (step hit alg i P).cost ρ w ≤ P.cost ρ w + (if detected hit w i then 0.02 else 0) +
      (if hit i (w i) w then 5 else 0) := by
  rw [one_div,Real.log_inv] at hρ
  by_cases hf : hit i false w <;> by_cases ht : hit i true w <;> cases hb : w i <;>
    simp [step,Protocol.cost,detected,hf,ht,hb] <;> linarith

theorem program_cost (ρ : ℝ) (hρ : (D:ℝ)*log (1/ρ) = 0.01) (C : Finset (Fin m))
    (l : List (Fin m)) (hl : l.Nodup) (w : Word m) :
    (program hit alg C l).cost ρ w ≤
      ∑ i ∈ l.toFinset, ((if i ∉ C ∧ detected hit w i then (0.02:ℝ) else 0) +
        (if hit i (w i) w then 5 else 0)) := by
  induction l with
  | nil => simp [program,Protocol.cost]
  | cons i l ih =>
    obtain ⟨hnot,hd⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,sum_insert (by simpa using hnot)]
    have hh := ih hd
    by_cases h : i ∈ C
    · simp [program,h]
      split <;> linarith
    · simp only [program, h, not_false_eq_true, true_and, if_false]
      exact (step_cost hit alg ρ hρ i _ w).trans (by linarith)

variable {X : Type*} [Fintype X]
variable (Z : Word m → X) (inherited : X → Finset (Fin m))
def allTests (x : X) := program hit alg (inherited x) (univ : Finset (Fin m)).toList
def output (w : Word m) := Protocol.record Z (allTests hit alg inherited) w

omit [Fintype X] in
private theorem output_eq {w v : Word m} (h : output hit alg Z inherited w = output hit alg Z inherited v) :
    Z w = Z v ∧ (allTests hit alg inherited (Z w)).trace w = (allTests hit alg inherited (Z v)).trace v :=
  Prod.mk_inj.mp ((same_class _ w v).mp h)

omit [Fintype X] in
theorem output_certifies
    (hsub : ∀ w, inherited (Z w) ⊆ marks hit w)
    (hbits : ∀ w v, Z w = Z v → ∀ i ∈ inherited (Z w), w i = v i)
    {w v : Word m} (he : output hit alg Z inherited w = output hit alg Z inherited v) :
    marks hit w = marks hit v ∧ ∀ i ∈ marks hit w, w i = v i := by
  have ⟨hz,ht⟩ := output_eq hit alg Z inherited he
  rw [← hz] at ht
  have hd := program_agrees hit alg (inherited (Z w)) (univ : Finset (Fin m)).toList w v ht
  have heq (i : Fin m) : (i ∈ marks hit w ↔ i ∈ marks hit v) ∧ (i ∈ marks hit w → w i = v i) := by
    by_cases hi : i ∈ inherited (Z w)
    · exact ⟨iff_of_true (hsub w hi) (hsub v (hz ▸ hi)), fun _ => hbits w v hz i hi⟩
    · simpa [marks] using hd i (by simp) hi
  exact ⟨Finset.ext (fun i => (heq i).1), fun i => (heq i).2⟩

/-- Equation (4.1) after adding the entropy and average potential of the incoming record. -/
theorem budget (ρ : ℝ) (hp : 0 < ρ) (hq : ρ < 1) (hD : (D:ℝ)*log (1/ρ) = 0.01) :
    let out := output hit alg Z inherited
    ((Law.uniform (Word m)).map out).entropy + (𝔼 w, logWeight u ρ (out w)) ≤
      ((Law.uniform (Word m)).map Z).entropy + (𝔼 w, logWeight u ρ (classOf Z w)) +
        (𝔼 w, (0.02 * ((marks hit w \ inherited (Z w)).card:ℝ) +
          5 * ((univ.filter fun i => hit i (w i) w).card:ℝ))) := by
  intro out
  apply (Protocol.record_budget Z (allTests hit alg inherited) hp hq).trans
  apply add_le_add_right
  apply expect_le_expect
  intro w _
  have h := program_cost hit alg ρ hD (inherited (Z w)) (univ : Finset (Fin m)).toList univ.nodup_toList w
  apply h.trans_eq
  have he : (univ.filter (fun i => i ∉ inherited (Z w) ∧ detected hit w i)) =
      marks hit w \ inherited (Z w) := by ext i; simp [marks,and_comm]
  simp [sum_add_distrib,sum_ite,he,mul_comm]

end Node
end
end QSat
