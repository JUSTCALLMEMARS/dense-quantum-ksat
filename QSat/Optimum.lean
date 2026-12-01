import QSat.Loss
import QSat.Coupling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Attainment, continuity, and both endpoints of the interpolation -/
namespace QSat
open Finset Instance
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k d m : ℕ}

private abbrev Profiles (Φ : Instance V k d) := Set.range Φ.violations

private def representative (Φ : Instance V k d) (h : Profiles Φ) : Assignment V d := h.2.choose

private theorem profile_matches (Φ : Instance V k d) (P : V → ℝ) (z : Assignment V d) :
    let h : Profiles Φ := ⟨Φ.violations z, z, rfl⟩
    populationLoss Φ P (representative Φ h) = populationLoss Φ P z := by
  intro h
  have e := h.2.choose_spec
  change Φ.violations (representative Φ h) = Φ.violations z at e
  have hv (T : Finset V) : ¬Φ.Passes (representative Φ h) T ↔ ¬Φ.Passes z T := by
    rw [← mem_violations, ← mem_violations, e]
  simp [populationLoss,orderedLoss,hv]

private theorem profiles_nonempty (Φ : Instance V k d) (hd : 0 < d) :
    (univ : Finset (Profiles Φ)).Nonempty :=
  ⟨⟨_, (fun _ => standardState hd), rfl⟩,mem_univ _⟩

def optimalLoss (Φ : Instance V k d) (hd : 0 < d) (P : V → ℝ) : ℝ :=
  univ.inf' (profiles_nonempty Φ hd) (fun h => populationLoss Φ P (representative Φ h))

theorem optimal_le (Φ : Instance V k d) (hd : 0 < d) (P : V → ℝ) (z : Assignment V d) :
    optimalLoss Φ hd P ≤ populationLoss Φ P z :=
  (inf'_le _ (mem_univ (⟨_,z,rfl⟩ : Profiles Φ))).trans_eq (profile_matches Φ P z)

theorem exists_optimal (Φ : Instance V k d) (hd : 0 < d) (P : V → ℝ) :
    ∃ z, populationLoss Φ P z = optimalLoss Φ hd P := by
  obtain ⟨h,_,he⟩ := exists_mem_eq_inf' (profiles_nonempty Φ hd)
    (fun h => populationLoss Φ P (representative Φ h))
  exact ⟨_,he.symm⟩

def optimizer (Φ : Instance V k d) (hd : 0 < d) (P : V → ℝ) := (exists_optimal Φ hd P).choose

@[simp] theorem optimizer_loss (Φ : Instance V k d) (hd : 0 < d) (P : V → ℝ) :
    populationLoss Φ P (optimizer Φ hd P) = optimalLoss Φ hd P :=
  (exists_optimal Φ hd P).choose_spec

theorem optimal_continuous (Φ : Instance V k d) (hd : 0 < d) (S μ : V → ℝ) :
    Continuous fun t => optimalLoss Φ hd (mixture S μ t) := by
  apply Continuous.finset_inf'_apply
  intro h _
  unfold populationLoss mixture
  fun_prop

/-- Empirical frequency in the ordered sample, including repeated draws. -/
def empirical (x : Fin m → V) (a : V) : ℝ := 𝔼 i : Fin m, if x i = a then 1 else 0

def uniformMass (V : Type*) [Fintype V] (_a : V) : ℝ := (Fintype.card V : ℝ)⁻¹

omit [Fintype V] in
theorem empirical_nonneg (x : Fin m → V) (a : V) : 0 ≤ empirical x a :=
  Finset.expect_nonneg (fun _ _ => by split <;> norm_num)

theorem empirical_apply (x : Fin m → V) (b : V → ℝ) :
    ∑ a, empirical x a * b a = 𝔼 i : Fin m, b (x i) := by
  simp only [empirical,Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

omit [DecidableEq V] in
theorem uniform_apply (b : V → ℝ) : ∑ a, uniformMass V a * b a = 𝔼 a, b a := by
  simp [uniformMass,Fintype.expect_eq_sum_div_card,← mul_sum,div_eq_inv_mul]

theorem optimal_nonneg (Φ : Instance V k d) (hd : 0 < d) {P : V → ℝ} (h : ∀ v, 0 ≤ P v) :
    0 ≤ optimalLoss Φ hd P := by
  rw [← optimizer_loss]
  exact sum_nonneg (fun x _ => mul_nonneg (prod_nonneg (fun i _ => h _))
    (by unfold orderedLoss; split <;> norm_num))

/-- On the acceptance event the minimum at the empirical endpoint is zero. -/
theorem optimal_empirical_zero (Φ : Instance V k d) (hd : 0 < d) (x : Fin m → V)
    (ha : (topPart Φ).Accepts (univ.image x)) : optimalLoss Φ hd (empirical x) = 0 := by
  obtain ⟨z,hz⟩ := ha
  apply le_antisymm ((optimal_le Φ hd _ z).trans _) (optimal_nonneg Φ hd (empirical_nonneg x))
  apply le_of_eq
  apply sum_eq_zero
  intro y _
  by_cases hs : orderedSupport y ⊆ univ.image x
  · have h := (passes_top Φ z _).mp (hz _ hs)
    have h' : ¬ ((orderedSupport y).card = k ∧ ¬Φ.Passes z (orderedSupport y)) :=
      fun ⟨hc,hf⟩ => hf (h hc)
    simp [orderedLoss,h']
  · obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    have h (i : Fin m) : x i ≠ y j := fun he => hv' (mem_image.mpr ⟨i,mem_univ _,he⟩)
    have he : empirical x (y j) = 0 := by simp [empirical,h]
    rw [prod_eq_zero (mem_univ j) he, zero_mul]

theorem uniform_population (Φ : Instance V k d) (z : Assignment V d) :
    populationLoss Φ (uniformMass V) z = (∑ x, orderedLoss Φ z x) / (Fintype.card V : ℝ)^k := by
  simp [populationLoss,uniformMass, ← mul_sum, div_eq_inv_mul]

/-- Each tuple has at least 2⁻ᵏ times its uniform weight at t=1/2. -/
theorem half_endpoint (Φ : Instance V k d) (hd : 0 < d) (x : Fin m → V) :
    delta Φ / 2^k ≤ optimalLoss Φ hd (mixture (empirical x) (uniformMass V) (1/2)) := by
  let P := mixture (empirical x) (uniformMass V) (1/2)
  let z := optimizer Φ hd P
  have hu := (delta_is_minimum Φ hd).2 (Set.mem_range_self z)
  rw [← uniform_population] at hu
  have hw (v : V) : uniformMass V v / 2 ≤ P v := by
    dsimp [P,mixture]
    linarith [empirical_nonneg x v]
  have htu (y : Fin k → V) : (∏ j, uniformMass V (y j)) / 2^k ≤ ∏ j, P (y j) := by
    calc
      _ = ∏ j, uniformMass V (y j) / 2 := by simp [prod_div_distrib]
      _ ≤ _ := prod_le_prod (fun i _ => by unfold uniformMass; positivity) (fun i _ => hw _)
  change _ ≤ optimalLoss Φ hd P
  rw [← optimizer_loss]
  apply (div_le_div_of_nonneg_right hu (by positivity)).trans
  unfold populationLoss
  rw [sum_div]
  apply sum_le_sum
  intro y _
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (htu y) (by unfold orderedLoss; split <;> norm_num)

end
end QSat
