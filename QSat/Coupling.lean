import QSat.Model
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Coupling i.i.d. vertices to an unordered uniform sample (§6.1) -/

namespace QSat
open Finset Instance
open scoped Pointwise BigOperators
noncomputable section

private theorem average_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → ℝ) : (𝔼 x : X, f (e x)) = 𝔼 y : Y, f y :=
  Fintype.expect_equiv e _ _ (fun _ => rfl)

/-- Averaging an observable over a uniformly random group element sends
each starting point to the uniform law of a finite transitive action. -/
theorem transitive_average {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (f : X → ℝ) (x : X) :
    (𝔼 g : G, f (g • x)) = 𝔼 y : X, f y := by
  classical
  let : Nonempty X := ⟨x⟩
  have hc (y : X) : (𝔼 g : G, f (g • y)) = 𝔼 g : G, f (g • x) := by
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G x y
    simp only [← mul_smul]
    exact average_equiv (Equiv.mulRight a) (fun g : G => f (g • x))
  have hperm (g : G) : (𝔼 y : X, f (g • y)) = 𝔼 y : X, f y :=
    average_equiv (MulAction.toPerm g) f
  calc
    _ = 𝔼 y : X, 𝔼 g : G, f (g • y) := by simp_rw [hc]; simp
    _ = 𝔼 g : G, 𝔼 y : X, f (g • y) := Finset.expect_comm ..
    _ = _ := by simp_rw [hperm]; simp

variable {V : Type*} [Fintype V] [DecidableEq V] {k d : ℕ}
open scoped Classical in
def acceptsIndicator (Φ : Instance V k d) (C : Finset V) : ℝ := if Φ.Accepts C then 1 else 0

def iidAccept (Φ : Instance V k d) (m : ℕ) : ℝ :=
  𝔼 x : Fin m → V, acceptsIndicator Φ (univ.image x)

private theorem mean_sample (Φ : Instance V k d) (m : ℕ) (hm : m ≤ Fintype.card V) :
    (𝔼 C : Set.powersetCard V m, acceptsIndicator Φ C.val) = 1 - Φ.rejectProb m := by
  classical
  let S := samples V m
  let e : Set.powersetCard V m ≃ ↥S :=
    Equiv.subtypeEquivRight (fun C => (mem_samples (V := V) (C := C)).symm)
  rw [← average_equiv e.symm (fun C : Set.powersetCard V m => acceptsIndicator Φ C.val)]
  change (𝔼 C : ↥S, acceptsIndicator Φ C.val) = _
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_coe_sort, Fintype.card_coe]
  have hh := Finset.card_filter_add_card_filter_not (s := S) Φ.Accepts
  have hpos : 0 < S.card := by simpa [S] using Nat.choose_pos hm
  simp only [acceptsIndicator, Finset.sum_boole]
  change _ = 1 - ((S.filter (fun C => ¬Φ.Accepts C)).card : ℝ) / S.card
  field_simp
  exact_mod_cast (show ((S.filter Φ.Accepts).card : ℤ) =
      (S.card : ℤ) - (S.filter fun C => ¬Φ.Accepts C).card by omega)

theorem canonical_le_iid [Nonempty V] (Φ : Instance V k d) (m : ℕ) (hm : m ≤ Fintype.card V) :
    1 - Φ.rejectProb m ≤ iidAccept Φ m := by
  classical
  let : MulAction.IsPretransitive (Equiv.Perm V) (Set.powersetCard V m) :=
    Set.powersetCard.isPretransitive
  have extend (x : Fin m → V) : ∃ C : Set.powersetCard V m, univ.image x ⊆ C.val := by
    obtain ⟨C, hC, hc⟩ := Finset.exists_superset_card_eq
      (show (univ.image x).card ≤ m by simpa using Finset.card_image_le (s := univ) (f := x)) hm
    exact ⟨⟨C, hc⟩, hC⟩
  choose B hB using extend
  have hmean (x : Fin m → V) :
      (𝔼 g : Equiv.Perm V, acceptsIndicator Φ (g • (B x).val)) = 1 - Φ.rejectProb m :=
    (transitive_average (G := Equiv.Perm V) (fun C : Set.powersetCard V m =>
      acceptsIndicator Φ C.val) (B x)).trans (mean_sample Φ m hm)
  have hsub (x : Fin m → V) (g : Equiv.Perm V) :
      univ.image (g ∘ x) ⊆ g • (B x).val := by
    rintro _ hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact Finset.smul_mem_smul_finset (hB x (mem_image_of_mem _ (mem_univ i)))
  have hcmp (x : Fin m → V) (g : Equiv.Perm V) : acceptsIndicator Φ (g • (B x).val) ≤
      acceptsIndicator Φ (univ.image (g ∘ x)) := by
    have := Instance.accepts_mono (Φ := Φ) (hsub x g)
    unfold acceptsIndicator
    split_ifs <;> simp_all
  have hinv (g : Equiv.Perm V) :
      (𝔼 x : Fin m → V, acceptsIndicator Φ (univ.image (g ∘ x))) = iidAccept Φ m :=
    average_equiv ((Equiv.refl (Fin m)).arrowCongr g)
      (fun x : Fin m → V => acceptsIndicator Φ (univ.image x))
  calc
    _ = 𝔼 x : Fin m → V, 𝔼 g : Equiv.Perm V, acceptsIndicator Φ (g • (B x).val) := by simp_rw [hmean]; simp
    _ ≤ 𝔼 x : Fin m → V, 𝔼 g : Equiv.Perm V, acceptsIndicator Φ (univ.image (g ∘ x)) :=
      expect_le_expect fun x _ => expect_le_expect fun g _ => hcmp x g
    _ = 𝔼 g : Equiv.Perm V, 𝔼 x : Fin m → V, acceptsIndicator Φ (univ.image (g ∘ x)) :=
      Finset.expect_comm ..
    _ = _ := by simp_rw [hinv]; simp

end
end QSat

