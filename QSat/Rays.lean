import QSat.Model

/-! # Independence of the representatives of the local rays (§1) -/
namespace QSat
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k d : ℕ}

theorem tensor_rescale {ι : Type*} [Fintype ι] (c : ι → ℂ) (u : ι → Local d) :
    tensor (fun i => c i • u i) = (∏ i, c i) • tensor u := by
  ext a
  change (∏ i, c i * u i (a i)) = (∏ i, c i) * ∏ i, u i (a i)
  exact Finset.prod_mul_distrib

theorem passes_rescale (Φ : Instance V k d) (e : Finset V) (z w : Assignment V d)
    (c : V → ℂ) (hc : ∀ v ∈ e, c v ≠ 0) (hw : ∀ v ∈ e, (w v).val = c v • (z v).val) :
    Φ.Passes w e ↔ Φ.Passes z e := by
  have he : (fun i : e => (w i).val) = fun i : e => c i • (z i).val :=
    funext fun i => hw i i.property
  have hn : (∏ i : e, c i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hc i i.property)
  unfold Instance.Passes
  rw [he, tensor_rescale, map_smul]
  exact smul_eq_zero.trans (or_iff_right hn)

theorem product_range_finrank_one {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → State d) :
    Module.finrank ℂ (ℂ ∙ tensor (fun i => (u i).val)) = 1 :=
  finrank_span_singleton (tensor_ne_zero u)

end
end QSat

