import QSat.Optimum
import QSat.Information

/-! # Independent external identities and their mixture law (§5.2) -/
namespace QSat
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Law
variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]

def power (P : Law X) (J : Type*) [Fintype J] [DecidableEq J] : Law (J → X) where
  mass x := ∏ j, P.mass (x j)
  nonneg x := prod_nonneg (fun _ _ => P.nonneg _)
  total := by
    rw [← Fintype.prod_sum (f := fun (_ : J) (x : X) => P.mass x)]
    simp [P.total]

theorem power_map_mean [DecidableEq J] (P : Law X) (g : X → Y) (f : (J → Y) → ℝ) :
    (P.power J).mean (fun x => f (g ∘ x)) = ((P.map g).power J).mean f := by
  classical
  change _ = ∑ y, (∏ j, ∑ x : X, if g x = y j then P.mass x else 0) * f y
  simp_rw [Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  symm
  rw [sum_eq_single (g ∘ x)]
  · simp [power,Function.comp_def]
  · intro y _ hy
    have hn : ∃ j, g (x j) ≠ y j := Function.ne_iff.mp (Ne.symm hy)
    obtain ⟨j,hj⟩ := hn
    rw [prod_eq_zero (mem_univ j) (if_neg hj),zero_mul]
  · simp

end Law

namespace External
variable {V : Type*} [Fintype V] [DecidableEq V] {m s : ℕ}

abbrev Pick (m : ℕ) (V : Type*) := Fin m ⊕ V
abbrev Ids (m s : ℕ) (V : Type*) := Fin s → Pick m V

def slotLaw [Nonempty V] (hm : 0 < m) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : Law (Pick m V) where
  mass := Sum.elim (fun _ => (1-t)/(m:ℝ)) (fun _ => t / (Fintype.card V : ℝ))
  nonneg x := by cases x <;> dsimp <;> positivity
  total := by
    have h : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [Fintype.sum_sum_type]
    field_simp
    ring

def actual (x : Fin m → V) : Pick m V → V := Sum.elim x id

theorem slot_mass [Nonempty V] (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x : Fin m → V) (a : V) :
    ((slotLaw hm t ht ht').map (actual x)).mass a = mixture (empirical x) (uniformMass V) t a := by
  classical
  simp only [Law.map,Fintype.sum_sum_type]
  trans (∑ i : Fin m, if x i = a then (1-t)/(m:ℝ) else 0) +
    (∑ v : V, if v = a then t/(Fintype.card V : ℝ) else 0)
  · congr 1
    · apply sum_congr rfl
      intro i _
      by_cases h : x i = a <;> simp [actual,slotLaw,h]
    · apply sum_congr rfl
      intro v _
      by_cases h : v = a <;> simp [actual,slotLaw,h]
  have he (i : Fin m) : (if x i = a then (1-t)/(m:ℝ) else 0) =
      ((1-t)/(m:ℝ)) * (if x i = a then 1 else 0) := by split <;> simp
  simp only [he,← mul_sum,Finset.sum_ite_eq',mem_univ,if_true,
    empirical,mixture,uniformMass,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  ring

theorem mean_external [Nonempty V] (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x : Fin m → V) (f : (Fin s → V) → ℝ) :
    ((slotLaw hm t ht ht').power (Fin s)).mean (fun a => f (actual x ∘ a)) =
      ∑ y, (∏ j, mixture (empirical x) (uniformMass V) t (y j)) * f y := by
  rw [Law.power_map_mean]
  simp only [Law.mean,Law.power,slot_mass]

end External
end
end QSat
