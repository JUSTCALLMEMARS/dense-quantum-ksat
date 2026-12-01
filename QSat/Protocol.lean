import QSat.Cell

/-! # Entropy accounting along an adaptive sequence of tests and disclosed bits -/
namespace QSat
open Finset Real
open scoped Classical
noncomputable section
namespace Evaluation
variable {Ω σ : Type*} [Fintype Ω] {u : Ω → σ → ℂ} {D : ℕ}

/-- Children of a decision are ordered as false then true. -/
inductive Protocol (u : Ω → σ → ℂ) (D : ℕ) where
  | stop
  | test (q : Ω → Prop) (alg : Algebraic u D q) (no yes : Protocol u D)
  | correct (wrong : Ω → Prop) (no yes : Protocol u D)

namespace Protocol
def trace : Protocol u D → Ω → List Bool
  | .stop, _ => []
  | .test q _ no yes, w | .correct q no yes, w =>
    if q w then true :: yes.trace w else false :: no.trace w

def cost (ρ : ℝ) : Protocol u D → Ω → ℝ
  | .stop, _ => 0
  | .test q _ no yes, w => if q w then D * log (1/ρ) + yes.cost ρ w else no.cost ρ w
  | .correct q no yes, w => if q w then 0.01 + 5 + yes.cost ρ w else 0.01 + no.cost ρ w

def fibre (P : Protocol u D) (T : Finset Ω) (w : Ω) := T.filter fun v => P.trace v = P.trace w

omit [Fintype Ω] in
private theorem binary_sum (T : Finset Ω) (q : Ω → Prop) (f g : Ω → ℝ) :
    ∑ w ∈ T, (if q w then f w else g w) =
      (∑ w ∈ T.filter (fun v => ¬q v), g w) + ∑ w ∈ T.filter q, f w := by
  rw [sum_ite,add_comm]

omit [Fintype Ω] in
private theorem charge (T : Finset Ω) (q : Ω → Prop) (P Q : Protocol u D) (c₀ c₁ ρ : ℝ)
    (hi : ∀ (R : Protocol u D), R = P ∨ R = Q → ∀ S,
      ∑ w ∈ S, (density u ρ (R.fibre S w)-R.cost ρ w) ≤ content u ρ S)
    (hb : content u ρ (T.filter (fun v => ¬q v)) + content u ρ (T.filter q) ≤
      content u ρ T + c₀*(T.filter (fun v => ¬q v)).card + c₁*(T.filter q).card) :
    ∑ w ∈ T, (if q w then density u ρ (Q.fibre (T.filter q) w) - (c₁ + Q.cost ρ w)
      else density u ρ (P.fibre (T.filter (fun v => ¬q v)) w) - (c₀ + P.cost ρ w)) ≤ content u ρ T := by
  have hp := hi P (Or.inl rfl) (T.filter fun v => ¬q v)
  have hq := hi Q (Or.inr rfl) (T.filter q)
  rw [binary_sum]
  simp only [sub_add_eq_sub_sub_swap,sum_sub_distrib,sum_const,nsmul_eq_mul] at *
  linarith

/-- Local form of the chain rule and the potential telescope on one node. -/
theorem budget (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) (P : Protocol u D) (T : Finset Ω) :
    ∑ w ∈ T, (density u ρ (P.fibre T w) - P.cost ρ w) ≤ content u ρ T := by
  induction P generalizing T with
  | stop => simp [fibre,trace,cost,content]
  | test q h P Q hp hq =>
    have hb := polynomial_split u hρ hρ' h T
    have hh := charge T q P Q 0 (D*log (1/ρ)) ρ (by
      rintro R (rfl | rfl) <;> assumption) (by simpa using hb)
    refine le_trans ?_ hh
    apply le_of_eq
    apply sum_congr rfl
    intro w _
    unfold fibre
    simp only [trace,cost]
    by_cases h : q w <;> simp [h]
    all_goals
      apply congrArg (density u ρ)
      ext v
      by_cases hv : q v <;> simp [hv]
  | correct q P Q hp hq =>
    have hb := correction_split u hρ hρ' T q
    have hc := card_filter_add_card_filter_not (s := T) q
    have hr : ((T.filter q).card:ℝ) + (T.filter (fun v => ¬q v)).card = T.card := by exact_mod_cast hc
    have hh := charge T q P Q 0.01 (0.01+5) ρ (by
      rintro R (rfl | rfl) <;> assumption) (by linarith)
    refine le_trans ?_ hh
    apply le_of_eq
    apply sum_congr rfl
    intro w _
    unfold fibre
    simp only [trace,cost]
    by_cases h : q w <;> simp [h]
    all_goals
      apply congrArg (density u ρ)
      ext v
      by_cases hv : q v <;> simp [hv]

end Protocol
end Evaluation
end
end QSat
