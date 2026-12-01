import QSat.Potential

/-! # The explicit potential bound R(T) ≤ (1−ρ)⁻ᵃ of §3.3 -/
namespace QSat.Evaluation
open Finset MvPolynomial
noncomputable section
variable {Ω σ τ : Type*} {ρ : ℝ}

theorem weight_reindex_le (v : Ω → τ → ℂ) (e : σ → τ) (T : Finset Ω) (hp : 0 < ρ) (hq : ρ < 1) :
    weight (fun w => v w ∘ e) ρ T ≤ weight v ρ T := by
  have hr (j : ℕ) : rank (fun w => v w ∘ e) T j ≤ rank v T j := by
    apply Submodule.finrank_mono
    rintro z ⟨P,hP,hz⟩
    exact ⟨rename e P,(totalDegree_rename_le ..).trans hP,fun w => by simpa [eval_rename] using hz w⟩
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hq.le)
  exact (summable_rank _ hp.le hq T).tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left
    (by exact_mod_cast hr j) (pow_nonneg hp.le j)) (summable_rank _ hp.le hq T)

private theorem one_coordinate {ρ : ℝ} (hp : 0 < ρ) (hq : ρ < 1) :
    coordinateCap 1 ρ = 1/(1-ρ) := by
  have hg := tsum_choose_mul_geometric_of_norm_lt_one 1 (show ‖ρ‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos hp])
  have he : (∑' j : ℕ, ρ^j*(j+1:ℝ)^1) = 1/(1-ρ)^2 := by
    simpa [mul_comm] using hg
  rw [coordinateCap,he]
  field_simp [(sub_pos.mpr hq).ne']

private theorem fin_weight_bound (a : ℕ) (v : Ω → Fin a → ℂ) (T : Finset Ω) (hp : 0 < ρ) (hq : ρ < 1) :
    weight v ρ T ≤ (1/(1-ρ))^a := by
  induction a with
  | zero =>
    have hh := weight_le_coordinateCap v hp hq T
    simpa [coordinateCap,tsum_geometric_of_lt_one hp.le hq,(sub_pos.mpr hq).ne'] using hh
  | succ a ih =>
    let L (w : Ω) (i : Fin a) := v w (i.castAdd 1)
    let R (w : Ω) (i : Fin 1) := v w (i.natAdd a)
    let U (w : Ω) := Sum.elim (L w) (R w)
    have he : (fun w => U w ∘ (finSumFinEquiv (m := a) (n := 1)).symm) = v := by
      funext w i
      induction i using Fin.addCases <;> simp [U,L,R]
    have hl := weight_reindex_le U finSumFinEquiv.symm T hp hq
    rw [he] at hl
    apply (hl.trans (lemma4 L R T hp hq)).trans
    rw [pow_succ]
    apply mul_le_mul (ih L) _ (weight_nonneg _ hp.le hq.le _) (by positivity)
    simpa only [Fintype.card_fin,one_coordinate hp hq] using weight_le_coordinateCap R hp hq T

theorem dimension_bound [Fintype σ] (u : Ω → σ → ℂ) (T : Finset Ω) (hp : 0 < ρ) (hq : ρ < 1) :
    weight u ρ T ≤ (1/(1-ρ))^(Fintype.card σ) := by
  let e := Fintype.equivFin σ
  let v (w : Ω) := u w ∘ e.symm
  have he : (fun w => v w ∘ e) = u := by funext w i; simp [v]
  exact (he ▸ weight_reindex_le v e T hp hq).trans (fin_weight_bound _ v T hp hq)

end
end QSat.Evaluation
