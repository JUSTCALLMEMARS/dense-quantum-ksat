import QSat.Optimum
import QSat.Transfer
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Integration of the one-site comparison (§5.3).
At a crossing of minimizing polynomials the active polynomial bounds the
right slope from above. This applies Grönwall directly to the continuous
minimum, without choosing derivatives on the finite set of crossings. -/
namespace QSat
open Finset Filter Set Real
open scoped BigOperators Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {s d m : ℕ}

def sampleMix (x : Fin m → V) := mixture (empirical x) (uniformMass V)

def sampleBest (Φ : Instance V (s+1) d) (hd : 0 < d) (x : Fin m → V) (t : ℝ) :=
  siteLoss Φ (sampleMix x t) (optimizer Φ hd (sampleMix x t))

def acceptedWeight (Φ : Instance V (s+1) d) (x : Fin m → V) :=
  acceptsIndicator (topPart Φ) (univ.image x)

theorem weight_nonnegative (Φ : Instance V (s+1) d) (x : Fin m → V) :
    0 ≤ acceptedWeight Φ x := by unfold acceptedWeight acceptsIndicator; split <;> norm_num

def testedMean (Φ : Instance V (s+1) d) (m : ℕ) (f : (Fin m → V) → ℝ) : ℝ :=
  𝔼 x : Fin m → V, acceptedWeight Φ x * f x

theorem testedMean_mono (Φ : Instance V (s+1) d) {f g : (Fin m → V) → ℝ}
    (h : ∀ x, f x ≤ g x) : testedMean Φ m f ≤ testedMean Φ m g :=
  expect_le_expect (fun x _ => mul_le_mul_of_nonneg_left (h x) (weight_nonnegative Φ x))

/-- The two sides of (5.4) use the same acceptance event and optimizer. -/
def SiteComparison (s d : ℕ) (hd : 0 < d) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (Φ : Instance (Fin n) (s+1) d)
    (t : ℝ), 0 < t → t ≤ 1/2 →
    testedMean Φ m (fun x => ∑ a, uniformMass (Fin n) a * sampleBest Φ hd x t a) ≤
      C * (1 / (m : ℝ) + testedMean Φ m (fun x => ∑ a, empirical x a * sampleBest Φ hd x t a))

theorem mix_nonnegative (x : Fin m → V) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (a : V) :
    0 ≤ sampleMix x t a := by
  unfold sampleMix mixture uniformMass
  have := empirical_nonneg x a
  positivity

/-- The intermediate bound S b ≤ Fₛ(t)/(1−t) in (5.5). -/
theorem training_ratio (Φ : Instance V (s+1) d) (hd : 0 < d) (x : Fin m → V)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ∑ a, empirical x a * sampleBest Φ hd x t a ≤ optimalLoss Φ hd (sampleMix x t) / (1-t) := by
  rw [le_div_iff₀ (sub_pos.mpr ht'), ← optimizer_loss, population_eq_sites, sum_mul]
  apply sum_le_sum
  intro a _
  have hb := site_nonneg Φ (mix_nonnegative x ht ht'.le) (optimizer Φ hd (sampleMix x t)) a
  have hu : 0 ≤ uniformMass V a := by unfold uniformMass; positivity
  have hP : (1-t) * empirical x a ≤ sampleMix x t a := le_add_of_nonneg_right (mul_nonneg ht hu)
  exact (show empirical x a * sampleBest Φ hd x t a * (1-t) =
    ((1-t) * empirical x a) * sampleBest Φ hd x t a by ring).le.trans (mul_le_mul_of_nonneg_right hP hb)

theorem training_le_twice (Φ : Instance V (s+1) d) (hd : 0 < d) (x : Fin m → V)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    ∑ a, empirical x a * sampleBest Φ hd x t a ≤ 2 * optimalLoss Φ hd (sampleMix x t) := by
  have hlt : t < 1 := by linarith
  apply (training_ratio Φ hd x ht hlt).trans
  apply (div_le_iff₀ (sub_pos.mpr hlt)).2
  have hF := optimal_nonneg Φ hd (mix_nonnegative x ht hlt.le)
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht') hF]

/-- Equation (5.6) at every differentiability point of the minimum. The
minimizer chosen at t is held fixed when differentiating its polynomial. -/
theorem optimal_derivative (Φ : Instance V (s+1) d) (hd : 0 < d) (x : Fin m → V) (t : ℝ)
    (hF : DifferentiableAt ℝ (fun r => optimalLoss Φ hd (sampleMix x r)) t) :
    deriv (fun r => optimalLoss Φ hd (sampleMix x r)) t =
      ((s+1 : ℕ) : ℝ) * ∑ a, (uniformMass V a - empirical x a) * sampleBest Φ hd x t a := by
  let z := optimizer Φ hd (sampleMix x t)
  let F (r : ℝ) := optimalLoss Φ hd (sampleMix x r)
  let f (r : ℝ) := populationLoss Φ (sampleMix x r) z
  have he : f t = F t := optimizer_loss Φ hd _
  have hmin : IsLocalMin (fun r => f r - F r) t := by
    apply Filter.Eventually.of_forall
    intro r
    change f t - F t ≤ f r - F r
    rw [he,sub_self]
    exact sub_nonneg.mpr (optimal_le Φ hd _ z)
  have hf := loss_derivative Φ (empirical x) (uniformMass V) z t
  exact (sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hf.sub hF.hasDerivAt))).symm

private theorem gronwall_interior {F : ℝ → ℝ} {A m : ℝ} (hA : 0 < A)
    (hF : Continuous F) (h0 : F 0 = 0)
    (hcmp : ∀ t ∈ Ioo (0:ℝ) (1/2), ∃ f : ℝ → ℝ, ∃ v : ℝ,
      (∀ r, F r ≤ f r) ∧ F t = f t ∧ HasDerivAt f v t ∧ v ≤ A * F t + A/m) :
    F (1/2) ≤ (exp (A/2) - 1) / m := by
  have interior (a : ℝ) (ha : a ∈ Ioo (0:ℝ) (1/2)) :
      F (1/2) ≤ gronwallBound (F a) A (A/m) (1/2-a) := by
    apply le_gronwallBound_of_liminf_deriv_right_le (f' := fun t => A*F t + A/m)
      hF.continuousOn _ le_rfl (fun _ _ => le_rfl) _ ⟨ha.2.le,le_rfl⟩
    intro t ht r hr
    obtain ⟨f,v,hge,he,hd,hv⟩ := hcmp t ⟨ha.1.trans_le ht.1, ht.2⟩
    have hl := hd.hasDerivWithinAt (s := Ici t) |>.liminf_right_slope_le (hv.trans_lt hr)
    apply (hl.and_eventually (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[>] t, t < z)).mono
    rintro z ⟨hz,htz⟩
    apply lt_of_le_of_lt _ hz
    rw [he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hge z) _) (inv_nonneg.mpr (sub_nonneg.mpr htz.le))
  have hc : Continuous fun a => F a * exp (A*(1/2-a)) + (A/m)/A * (exp (A*(1/2-a))-1) := by fun_prop
  have hmem : (0:ℝ) ∈ closure (Ioo (0:ℝ) (1/2)) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1/2)]
    norm_num
  have hh := ContinuousWithinAt.closure_le hmem (continuousWithinAt_const (b := F (1/2)))
    hc.continuousWithinAt (fun a ha => by simpa [gronwallBound, hA.ne'] using interior a ha)
  simp only [h0,zero_mul,zero_add,sub_zero] at hh
  change F (1/2) ≤ _ at hh
  norm_num only [sub_zero, mul_one_div, h0, zero_mul, zero_add] at hh
  have hc' : A / m / A = 1/m := by field_simp [hA.ne']
  calc
    _ ≤ (A/m)/A * (exp (A/2)-1) := hh
    _ = _ := by rw [hc']; ring

/-- Equations (5.4)–(5.7) for the actual i.i.d. sampler. -/
theorem iid_of_siteComparison {s d : ℕ} (hd : 0 < d) (H : SiteComparison s d hd) :
    IIDEstimate (s+1) d := by
  obtain ⟨C,hC,hcomp⟩ := H
  let k : ℝ := (s+1 : ℕ)
  let A := 2*k*C
  have hk : 0 < k := by dsimp [k]; positivity
  have hA : 0 < A := mul_pos (mul_pos (by norm_num) hk) (by linarith)
  have hexp : 0 < exp (A/2) - 1 := by rw [sub_pos,one_lt_exp_iff]; positivity
  refine ⟨2^(s+1) * (exp (A/2)-1), by positivity, ?_⟩
  intro n hn Φ m hm hδ
  let F (t : ℝ) := testedMean Φ m (fun x => optimalLoss Φ hd (sampleMix x t))
  have hcont : Continuous F := by
    unfold F testedMean
    simp only [Fintype.expect_eq_sum_div_card]
    exact (continuous_finsetSum _ (fun x _ => continuous_const.mul
      (optimal_continuous Φ hd (empirical x) (uniformMass (Fin n))))).div_const _
  have h0 : F 0 = 0 := by
    apply expect_eq_zero
    intro x _
    classical
    by_cases ha : (topPart Φ).Accepts (univ.image x)
    · have he : sampleMix x 0 = empirical x := by ext; simp [sampleMix,mixture]
      simp only [he,optimal_empirical_zero Φ hd x ha,mul_zero]
    · simp [acceptedWeight,acceptsIndicator,ha]
  have hder (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (1/2)) :
      ∃ f : ℝ → ℝ, ∃ v : ℝ, (∀ r, F r ≤ f r) ∧ F t = f t ∧
        HasDerivAt f v t ∧ v ≤ A * F t + A/m := by
    let z (x : Fin m → Fin n) := optimizer Φ hd (sampleMix x t)
    let b := fun (x : Fin m → Fin n) => sampleBest Φ hd x t
    let U := testedMean Φ m (fun x => ∑ a, uniformMass (Fin n) a * b x a)
    let S := testedMean Φ m (fun x => ∑ a, empirical x a * b x a)
    refine ⟨fun r => testedMean Φ m (fun x => populationLoss Φ (sampleMix x r) (z x)), k*(U-S),
      fun r => testedMean_mono Φ (fun x => optimal_le Φ hd _ _), ?_, ?_, ?_⟩
    · simp [F,z]
    · have hx (x : Fin m → Fin n) := (loss_derivative Φ (empirical x)
        (uniformMass (Fin n)) (z x) t).const_mul (acceptedWeight Φ x)
      unfold testedMean
      simp only [Fintype.expect_eq_sum_div_card]
      apply ((HasDerivAt.fun_sum (u := univ) (fun x _ => hx x)).div_const _).congr_deriv
      simp only [U,S,testedMean,Fintype.expect_eq_sum_div_card,sub_mul,sum_sub_distrib]
      simp only [← sub_div, ← sum_sub_distrib, b,sampleBest,sampleMix,z]
      simp only [mul_sub, mul_sum, ← mul_div_assoc, k]
      congr 1
      apply sum_congr rfl
      intro x _
      ring_nf
      rw [sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro a _
      ring
    · have h₁ : U ≤ C * (1 / (m : ℝ) + S) := hcomp n m hn hm Φ t ht.1 ht.2.le
      have h₂ : S ≤ 2 * F t := by
        apply (testedMean_mono Φ (fun x => training_le_twice Φ hd x ht.1.le ht.2.le)).trans_eq
        simp only [testedMean,F,Fintype.expect_eq_sum_div_card, ← mul_div_assoc, mul_sum]
        congr 1
        apply sum_congr rfl
        intro x _
        ring
      have hm' : (0:ℝ) < m := by exact_mod_cast hm
      dsimp only [A]
      have hF : 0 ≤ F t := by
        apply expect_nonneg
        exact fun x _ => mul_nonneg (weight_nonnegative Φ x)
          (optimal_nonneg Φ hd (mix_nonnegative x ht.1.le (by linarith [ht.2])))
      rw [div_eq_mul_inv] at h₁ ⊢
      nlinarith only [mul_le_mul_of_nonneg_left h₁ hk.le,
        mul_le_mul_of_nonneg_left h₂ (mul_nonneg hk.le (sub_nonneg.mpr hC)),
        mul_nonneg (mul_nonneg hk.le (show 0 ≤ C by linarith)) (inv_nonneg.mpr hm'.le),
        mul_nonneg hk.le hF]
  have hupper := gronwall_interior hA hcont h0 hder
  have hlower : iidAccept (topPart Φ) m * (delta Φ / 2^(s+1)) ≤ F (1/2) := by
    have h := testedMean_mono Φ (fun x : Fin m → Fin n => half_endpoint Φ hd x)
    apply le_trans _ h
    unfold iidAccept testedMean acceptedWeight
    simp only [Fintype.expect_eq_sum_div_card, ← sum_mul]
    exact le_of_eq (by ring)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  apply (le_div_iff₀ (mul_pos hm' hδ)).2
  have hf := hlower.trans hupper
  have hpow : (0:ℝ) < 2^(s+1) := by positivity
  field_simp [hm'.ne',hpow.ne'] at hf
  nlinarith only [hf]

end
end QSat
