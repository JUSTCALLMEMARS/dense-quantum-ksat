import QSat.Interpolation
import QSat.ProbeInstance
import QSat.GhostSample
import QSat.Comparison

/-! # From the paired sampling theorem to Theorem 1 (§§5–6) -/
namespace QSat
open Finset External ConditionalRows
open scoped BigOperators Classical
noncomputable section

theorem siteComparison_of_paired {s d : ℕ} (hd : 0 < d)
    (H : PairedComparison d (1+s+s) (featureCount s d)) : SiteComparison s d hd := by
  obtain ⟨C,hC,h⟩ := H
  refine ⟨C,hC,?_⟩
  intro n m hn hm Φ t ht ht'
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let B (x : Fin m → Fin n) (a : Fin n) := acceptedWeight Φ x * sampleBest Φ hd x t a
  have hgo (Z : Candidates m (Fin n)) :
      (𝔼 w : Word m, ∑ i, B (selected Z w) (Z i (!(w i)))) ≤
        C * (1 + 𝔼 w : Word m, ∑ i, B (selected Z w) (Z i (w i))) := by
    let z (w : Word m) := optimizer Φ hd (sampleMix (selected Z w) t)
    let P := (slotLaw (V := Fin n) hm t ht.le (by linarith)).power (Fin s)
    let M := asProbe Φ Z z P
    have hbest (w : Word m) (i : Fin m) (b : Bool) : M.best w i b = B (selected Z w) (Z i b) := by
      let x := selected Z w
      let a := Z i b
      have hu (u : State d) : M.loss w i b u = acceptedWeight Φ x *
          siteLoss Φ (sampleMix x t) (Function.update (z w) a u) a := asProbe_loss Φ hm Z z ht.le
        (by linarith) w i b u
      have hp : 0 < sampleMix x t a := by
        change 0 < (1-t)*empirical x a + t*(Fintype.card (Fin n) : ℝ)⁻¹
        apply add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (empirical_nonneg x a))
        exact mul_pos ht (inv_pos.mpr (by simp; exact_mod_cast hn))
      have hmin (u : State d) : siteLoss Φ (sampleMix x t) (z w) a ≤
          siteLoss Φ (sampleMix x t) (Function.update (z w) a u) a := by
        apply best_site_of_minimum _ _ _ hp
        intro v
        exact (optimizer_loss Φ hd _).le.trans (optimal_le Φ hd _ v)
      have ha : M.loss w i b (z w a) = B x a := by
        rw [hu,Function.update_eq_self]
        rfl
      apply le_antisymm
      · exact ((M.best_is_minimum hd w i b).2 (Set.mem_range_self (z w a))).trans_eq ha
      · obtain ⟨u,hu'⟩ := (M.best_is_minimum hd w i b).1
        rw [← hu',hu]
        exact mul_le_mul_of_nonneg_left (hmin u) (weight_nonnegative Φ x)
    simpa only [hbest] using h m _ M
  have hh := ghost_comparison hm B C hgo
  have hg (x : Fin m → Fin n) : (𝔼 a, B x a) =
      acceptedWeight Φ x * ∑ a, uniformMass (Fin n) a * sampleBest Φ hd x t a := by
    rw [uniform_apply]; exact mean_scale _ _
  have hs (x : Fin m → Fin n) : (𝔼 i, B x (x i)) =
      acceptedWeight Φ x * ∑ a, empirical x a * sampleBest Φ hd x t a := by
    rw [empirical_apply]; exact mean_scale _ _
  simpa only [hg,hs,testedMean] using hh

theorem iid_of_paired {s d : ℕ} (hd : 0 < d) (H : PairedComparison d (1+s+s) (featureCount s d)) :
    IIDEstimate (s+1) d := iid_of_siteComparison hd (siteComparison_of_paired hd H)

/-- Full transfer for arbitrary arity, dimension, ranks and mixed supports.
The only input here is the paired experiment of Theorem 3. -/
theorem optimalCanonicalSampling_of_paired
    (h : ∀ s d : ℕ, 0 < s → 0 < d → PairedComparison d (1+s+s) (featureCount s d)) :
    OptimalCanonicalSampling := by
  apply optimalCanonicalSampling_of_iid
  rintro (_ | s) d hk hd
  · omega
  · exact iid_of_paired hd (h s d (by omega) hd)

/-- Reduction to the transcript entropy estimate (4.6), with its original quantifiers. -/
theorem optimalCanonicalSampling_of_treeBudget
    (h : ∀ s d : ℕ, 0 < s → 0 < d → TreeBudget d (1+s+s) (featureCount s d)) :
    OptimalCanonicalSampling :=
  optimalCanonicalSampling_of_paired (fun s d hs hd => pairedComparison_of_treeBudget hd (h s d hs hd))

end
end QSat
