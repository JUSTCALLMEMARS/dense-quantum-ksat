import QSat.Transcript

/-! # Expectations over the two independent subtrees (§4.4) -/
namespace QSat
open Finset Real
open scoped Classical BigOperators
noncomputable section
namespace Law
variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]

theorem mean_sub (P : Law X) (f g : X → ℝ) :
    P.mean (fun x => f x - g x) = P.mean f - P.mean g := by
  simp [mean,mul_sub,sum_sub_distrib]

theorem mean_finSum (P : Law X) (f : X → J → ℝ) :
    P.mean (fun x => ∑ j, f x j) = ∑ j, P.mean (fun x => f x j) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem mean_expect (P : Law X) (f : X → Y → ℝ) :
    P.mean (fun x => 𝔼 y, f x y) = 𝔼 y, P.mean (fun x => f x y) := by
  simp only [mean,Fintype.expect_eq_sum_div_card,mul_div_assoc',mul_sum,sum_div,sum_comm (s := (univ : Finset X)) (t := (univ : Finset Y))]

end Law

namespace ProbeModel
variable {m d p D₀ r : ℕ} (M : ProbeModel m d p D₀ r)

def held (l : ℕ) := 𝔼 w : Word m, ∑ i, M.detection w i (!(w i)) l
def trained (l : ℕ) := 𝔼 w : Word m, ∑ i, M.detection w i (w i) l
def bothHeld (l : ℕ) := 𝔼 w : Word m, ∑ i, (M.detection w i (!(w i)) l)^2

private def ind (q : Prop) : ℝ := if q then 1 else 0
private theorem indicator_sum (q : Fin m → Prop) : ((univ.filter q).card : ℝ) = ∑ i, ind (q i) := by
  simp [ind,sum_boole]

theorem mean_trainCost (l : ℕ) : (M.nodeLaw (2^l)).mean (M.trainCost) = M.trained l := by
  unfold trainCost trained trainMarks
  simp_rw [indicator_sum,Law.mean_expect,Law.mean_finSum]
  simp only [ind,M.hits_mean]

theorem mean_markedCount (l : ℕ) : (M.nodeLaw (2^l)).mean M.markedCount ≤ M.held l + M.trained l := by
  unfold markedCount marked Node.marks held trained
  simp_rw [indicator_sum,Law.mean_expect,Law.mean_finSum]
  rw [←expect_add_distrib]
  apply expect_le_expect
  intro w _
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← M.hits_mean l w i (!(w i)),← M.hits_mean l w i (w i),← Law.mean_add]
  apply Law.mean_mono
  intro x
  cases hw : w i <;> by_cases h₀ : M.hits x w i false <;> by_cases h₁ : M.hits x w i true <;>
    simp [Node.detected,ind,h₀,h₁]

theorem mean_intersection (l : ℕ) :
    M.bothHeld l ≤ (M.nodeLaw (2^l)).mean (fun x => (M.nodeLaw (2^l)).mean (fun y => M.intersectionCount x y)) := by
  let P := M.nodeLaw (2^l)
  let hits (x : Draw r (2^l)) (w : Word m) (i : Fin m) := ind (M.hits x w i (!(w i)))
  have hf (x y : Draw r (2^l)) (w : Word m) :
      ∑ i, hits x w i * hits y w i ≤ ((M.marked x w ∩ M.marked y w).card:ℝ) := by
    have he (T : Finset (Fin m)) : (∑ i, if i ∈ T then (1:ℝ) else 0) = T.card := by simp
    rw [← he]
    apply sum_le_sum
    intro i _
    by_cases hx : M.hits x w i (!(w i)) <;> by_cases hy : M.hits y w i (!(w i))
    · cases hb : w i <;> simp_all [hits,ind,marked,Node.marks,Node.detected]
    all_goals simp [hits,ind,hx,hy]; split <;> norm_num
  have hpoint (x y : Draw r (2^l)) := expect_le_expect (s := univ) (fun w _ => hf x y w)
  have h := P.mean_mono (fun x => P.mean_mono (fun y => hpoint x y))
  apply le_trans _ h
  apply le_of_eq
  dsimp only [bothHeld]
  simp_rw [Law.mean_expect,Law.mean_finSum,Law.mean_mul]
  have hh (w : Word m) (i : Fin m) : P.mean (fun x => hits x w i) = M.detection w i (!(w i)) l :=
    M.hits_mean l w i (!(w i))
  simp_rw [hh]
  have hout (w : Word m) (i : Fin m) : P.mean (fun x => hits x w i * M.detection w i (!(w i)) l) =
      (M.detection w i (!(w i)) l)^2 := by
    simp_rw [mul_comm (hits _ _ _),Law.mean_mul,hh,pow_two]
  simp_rw [hout]

end ProbeModel
end
end QSat
