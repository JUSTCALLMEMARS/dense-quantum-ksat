import QSat.Model
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds

/-! # Ordered losses and restoration of smaller supports (§§5.1, 6.1) -/

namespace QSat
open Finset Instance
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k d : ℕ}

def topPart (Φ : Instance V k d) : Instance V k d where
  forbidden e := if e.card = k then Φ.forbidden e else ⊥
  absent e h := by split_ifs <;> simp_all [Φ.absent]

theorem passes_top (Φ : Instance V k d) (z : Assignment V d) (e : Finset V) :
    (topPart Φ).Passes z e ↔ e.card = k → Φ.Passes z e := by
  by_cases h : e.card = k <;> simp [Instance.passes_iff, topPart, h]

theorem top_accepts {Φ : Instance V k d} {C : Finset V} (h : Φ.Accepts C) :
    (topPart Φ).Accepts C := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, fun e he => (passes_top Φ z e).2 fun _ => hz e he⟩

def orderedSupport (x : Fin k → V) : Finset V := univ.image x

open scoped Classical in
def orderedLoss (Φ : Instance V k d) (z : Assignment V d) (x : Fin k → V) : ℝ :=
  if (orderedSupport x).card = k ∧ ¬Φ.Passes z (orderedSupport x) then 1 else 0

theorem orderedLoss_repeat (Φ : Instance V k d) (z : Assignment V d) {x : Fin k → V}
    (hx : ¬Function.Injective x) : orderedLoss Φ z x = 0 := by
  have hc : (orderedSupport x).card ≠ k := by
    intro h
    apply hx
    have hi := (card_image_iff (s := (univ : Finset (Fin k))) (f := x)).mp
      (by simpa [orderedSupport] using h)
    exact fun _ _ he => hi (mem_univ _) (mem_univ _) he
  simp [orderedLoss, hc]

private theorem ordering_count (e : Finset V) (he : e.card = k) :
    (univ.filter (fun x : Fin k → V => orderedSupport x = e)).card = k.factorial := by
  classical
  let A := {x : Fin k → V // orderedSupport x = e}
  let f (x : A) (i : Fin k) : e := ⟨x.val i, x.property.subset (mem_image_of_mem _ (mem_univ i))⟩
  have hf (x : A) : Function.Bijective (f x) := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, by simp [he]⟩
    intro v
    have hv := x.property.symm.subset v.property
    obtain ⟨i, _, hi⟩ := mem_image.mp hv
    exact ⟨i, Subtype.ext hi⟩
  let g (u : Fin k ≃ ↥e) : A :=
    ⟨fun i => (u i).val, by
      ext v
      constructor
      · intro hv
        obtain ⟨i, _, rfl⟩ := mem_image.mp hv
        exact (u i).property
      · intro hv
        exact mem_image.mpr ⟨u.symm ⟨v, hv⟩, mem_univ _, by simp⟩⟩
  let E : A ≃ (Fin k ≃ ↥e) :=
    { toFun := fun x => Equiv.ofBijective (f x) (hf x)
      invFun := g
      left_inv := fun _ => rfl
      right_inv := fun _ => Equiv.ext (fun _ => rfl) }
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr E).trans (by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [he]) : Fin k ≃ ↥e), Fintype.card_fin])

/-- Equation (5.1) for each assignment, before taking the attained minimum. -/
theorem ordered_loss_sum (Φ : Instance V k d) (z : Assignment V d) :
    ∑ x, orderedLoss Φ z x = (k.factorial : ℝ) * ((topPart Φ).violations z).card := by
  classical
  let T := (topPart Φ).violations z
  have hm (e : Finset V) : e ∈ T ↔ e.card = k ∧ ¬Φ.Passes z e := by
    simp [T, passes_top]
  have h := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (Fin k → V)) T orderedSupport
  have hs : ∑ e ∈ T, (univ.filter (fun x : Fin k → V => orderedSupport x = e)).card =
      T.card * k.factorial := by
    calc
      _ = ∑ _e ∈ T, k.factorial := sum_congr rfl (fun e he => ordering_count e ((hm e).1 he).1)
      _ = _ := by simp
  rw [hs] at h
  simp only [orderedLoss, ← hm, Finset.sum_boole]
  exact_mod_cast (h.symm.trans (Nat.mul_comm _ _))

def delta (Φ : Instance V k d) : ℝ :=
  k.factorial * ((topPart Φ).distance : ℝ) / (Fintype.card V : ℝ) ^ k

theorem delta_is_minimum (Φ : Instance V k d) (hd : 0 < d) :
    IsLeast (Set.range fun z : Assignment V d => (∑ x, orderedLoss Φ z x) / (Fintype.card V : ℝ) ^ k)
      (delta Φ) := by
  obtain ⟨z, hz⟩ := (topPart Φ).distance_attained hd
  refine ⟨⟨z, by dsimp only; rw [ordered_loss_sum, hz]; rfl⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  dsimp only
  rw [ordered_loss_sum]
  unfold delta
  gcongr
  exact_mod_cast (topPart Φ).distance_le w

theorem mixed_distance (Φ : Instance V k d) (hd : 0 < d) (hn : 0 < Fintype.card V) :
    Φ.distance ≤ (topPart Φ).distance + (k - 1) * (Fintype.card V) ^ (k - 1) := by
  classical
  let J := Icc 1 (k - 1)
  let small := J.biUnion (samples V)
  have hc : small.card ≤ (k - 1) * (Fintype.card V) ^ (k - 1) := by
    calc
      _ ≤ ∑ j ∈ J, (samples V j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ J, (Fintype.card V) ^ (k - 1) := by
        apply sum_le_sum
        intro j hj
        rw [card_samples]
        exact (Nat.choose_le_pow _ _).trans
          (Nat.pow_le_pow_right hn (mem_Icc.mp hj).2)
      _ = _ := by simp [J, Nat.card_Icc]
  obtain ⟨z, hz⟩ := (topPart Φ).distance_attained hd
  have hs : Φ.violations z ⊆ (topPart Φ).violations z ∪ small := by
    intro e he
    have hf := Instance.mem_violations.mp he
    by_cases h : e.card = k
    · exact mem_union_left _ (Instance.mem_violations.mpr (fun hp => hf ((passes_top Φ z e).mp hp h)))
    · apply mem_union_right
      have ha : ¬(e = ∅ ∨ k < e.card) := fun h => hf (Instance.passes_of_bot (Φ.absent e h) _)
      have hp : 0 < e.card := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun he => ha (Or.inl he)))
      exact mem_biUnion.mpr ⟨e.card, mem_Icc.mpr ⟨hp, by by_contra! hn'; exact ha (Or.inr (by omega))⟩,
        mem_samples.mpr rfl⟩
  calc
    _ ≤ _ := Φ.distance_le z
    _ ≤ _ := card_le_card hs
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by rw [hz]; omega

end
end QSat

