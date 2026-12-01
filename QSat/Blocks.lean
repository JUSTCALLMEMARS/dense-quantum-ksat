import QSat.Moment
import QSat.ProductCount

/-! # Cyclic rank-one product projectors (§6.2) -/

namespace QSat
open Finset
noncomputable section

/-- The groups are disjoint. Vertices outside their images are isolated. -/
structure Blocks (k n : ℕ) where
  size : Fin k → ℕ
  vertex : (i : Fin k) → Fin (size i) → Fin n
  group : Fin n → Fin k
  group_vertex : ∀ i a, group (vertex i a) = i
  vertex_inj : ∀ i, Function.Injective (vertex i)

namespace Blocks
variable {k n d : ℕ} (G : Blocks k n)
abbrev Tuple := (i : Fin k) → Fin (G.size i)

def edge (t : G.Tuple) : Finset (Fin n) := univ.image fun i => G.vertex i (t i)

@[simp] theorem vertex_mem (t : G.Tuple) (i : Fin k) : G.vertex i (t i) ∈ G.edge t :=
  mem_image_of_mem _ (mem_univ _)

@[simp] theorem edge_card (t : G.Tuple) : (G.edge t).card = k := by
  have hi : Function.Injective (fun i => G.vertex i (t i)) := by
    intro i j h
    simpa only [G.group_vertex] using congrArg G.group h
  simp [edge, Finset.card_image_of_injective _ hi]

theorem edge_inj : Function.Injective G.edge := by
  intro t u h
  funext i
  have hv := G.vertex_mem t i
  rw [h] at hv
  obtain ⟨j, _, hj⟩ := mem_image.mp hv
  have he : j = i := by simpa only [G.group_vertex] using congrArg G.group hj
  subst j
  exact G.vertex_inj i hj.symm

variable [NeZero k]

def direction (hd : 0 < d) (t : G.Tuple) (v : Fin n) : State d :=
  moment hd (G.vertex (G.group v + 1) (t (G.group v + 1))).val

def cyclic (hd : 0 < d) : Instance (Fin n) k d where
  forbidden e := if h : ∃ t, G.edge t = e then
      ℂ ∙ tensor (fun i : e => (G.direction hd h.choose i.val).val) else ⊥
  absent e he := by
    classical
    split_ifs with h
    · obtain ⟨t, rfl⟩ := h
      have hc := G.edge_card t
      rcases he with he | he
      · rw [he, card_empty] at hc
        exact False.elim (NeZero.ne k hc.symm)
      · omega
    · rfl

theorem forbidden_edge (hd : 0 < d) (t : G.Tuple) :
    (G.cyclic hd).forbidden (G.edge t) =
      ℂ ∙ tensor (fun i : G.edge t => (G.direction hd t i.val).val) := by
  classical
  let h : ∃ u, G.edge u = G.edge t := ⟨t, rfl⟩
  have ht : h.choose = t := G.edge_inj h.choose_spec
  simp [cyclic, ht]

theorem rank_one (hd : 0 < d) : (G.cyclic hd).OnlyRankOneProducts := by
  classical
  intro e he
  by_cases h : ∃ t, G.edge t = e
  · obtain ⟨t, rfl⟩ := h
    exact ⟨G.edge_card t, fun i => G.direction hd t i.val, G.forbidden_edge hd t⟩
  · exact False.elim (he (by simp [cyclic, h]))

theorem passes_edge (hd : 0 < d) (t : G.Tuple) (z : Assignment (Fin n) d) :
    (G.cyclic hd).Passes z (G.edge t) ↔ ∃ i : Fin k,
      amplitude (z (G.vertex i (t i))) (G.vertex (i + 1) (t (i + 1))).val = 0 := by
  classical
  rw [Instance.passes_iff, G.forbidden_edge, Submodule.mem_orthogonal_singleton_iff_inner_right,
    tensor_inner]
  simp only [direction, moment_amplitude, Finset.prod_eq_zero_iff, mem_univ, true_and]
  have hnext (i : Fin k) :
      G.vertex (G.group (G.vertex i (t i)) + 1) (t (G.group (G.vertex i (t i)) + 1)) =
        G.vertex (i + 1) (t (i + 1)) :=
    congrArg (fun j => G.vertex (j + 1) (t (j + 1))) (G.group_vertex i (t i))
  constructor
  · rintro ⟨⟨v, hv⟩, hz⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact ⟨i, by simpa only [hnext] using hz⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨G.vertex i (t i), G.vertex_mem t i⟩, by simpa only [hnext] using hi⟩

def rare : Finset (Fin n) := univ.image (G.vertex 0)

@[simp] theorem rare_card : G.rare.card = G.size 0 := by
  simp [rare, Finset.card_image_of_injective _ (G.vertex_inj 0)]

theorem accepts_few_rare (hd : 0 < d) (C : Finset (Fin n)) (h : (C ∩ G.rare).card < d) :
    (G.cyclic hd).Accepts C := by
  classical
  obtain ⟨w, hw⟩ := common_zero_state (C ∩ G.rare) Fin.val h
  refine ⟨fun _ => w, ?_⟩
  intro e he
  by_cases ht : ∃ t, G.edge t = e
  · obtain ⟨t, rfl⟩ := ht
    apply (G.passes_edge hd t _).2
    refine ⟨-1, ?_⟩
    rw [show G.vertex (-1 + 1) (t (-1 + 1)) = G.vertex 0 (t 0) from
      congrArg (fun j => G.vertex j (t j)) (neg_add_cancel (1 : Fin k))]
    exact hw _ (mem_inter.mpr ⟨he (G.vertex_mem t 0), mem_image_of_mem _ (mem_univ _)⟩)
  · exact Instance.passes_of_bot (by simp [cyclic, ht]) _

theorem distance_count (hd : 0 < d) (hk : 2 ≤ k)
    (hsize : ∀ i, 2 * k * d ≤ G.size i) :
    Fintype.card G.Tuple ≤ 2 * (G.cyclic hd).distance := by
  classical
  obtain ⟨z, hz⟩ := (G.cyclic hd).distance_attained hd
  let good := univ.filter fun t : G.Tuple => (G.cyclic hd).Passes z (G.edge t)
  let bad := univ.filter fun t : G.Tuple => ¬(G.cyclic hd).Passes z (G.edge t)
  let fails (i : Fin k) (x : Fin (G.size i)) (y : Fin (G.size (i + 1))) :=
    amplitude (z (G.vertex i x)) (G.vertex (i + 1) y).val = 0
  let hit (i : Fin k) := univ.filter fun t : G.Tuple => fails i (t i) (t (i + 1))
  have step (i : Fin k) : (hit i).card * (2 * k) ≤ Fintype.card G.Tuple := by
    have hi : i ≠ i + 1 := by
      intro hi
      have he : (0 : Fin k) = 1 := add_left_cancel ((add_zero i).trans hi)
      have hval := congrArg Fin.val he
      simp [Nat.mod_eq_of_lt (show 1 < k by omega)] at hval
    have bound (x : Fin (G.size i)) :
        (univ.filter fun y : Fin (G.size (i + 1)) => fails i x y).card ≤ d :=
      (moment_root_count univ _ (Fin.val_injective.comp (G.vertex_inj _))
        (z (G.vertex i x)) hd).le
    have h := two_coordinate_count (fun i => Fin (G.size i)) hi (fails i) d bound
    simp only [Fintype.card_fin] at h
    change (hit i).card * G.size (i + 1) ≤ d * Fintype.card G.Tuple at h
    have hl := Nat.mul_le_mul_left (hit i).card (hsize (i + 1))
    have h' : ((hit i).card * (2 * k)) * d ≤ Fintype.card G.Tuple * d := by
      rw [Nat.mul_assoc, Nat.mul_comm (Fintype.card G.Tuple) d]
      exact hl.trans h
    exact Nat.le_of_mul_le_mul_right h' hd
  have hs : good ⊆ univ.biUnion hit := by
    intro t ht
    obtain ⟨i, hi⟩ := (G.passes_edge hd t z).mp (mem_filter.mp ht).2
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hsum := (Finset.card_le_card hs).trans (Finset.card_biUnion_le)
  have h2 : good.card * 2 ≤ Fintype.card G.Tuple := by
    have hx : (good.card * 2) * k ≤ Fintype.card G.Tuple * k := calc
      _ = good.card * (2 * k) := by ring
      _ ≤ (∑ i, (hit i).card) * (2 * k) := Nat.mul_le_mul_right _ hsum
      _ = ∑ i, (hit i).card * (2 * k) := Finset.sum_mul ..
      _ ≤ ∑ _ : Fin k, Fintype.card G.Tuple := sum_le_sum (fun i _ => step i)
      _ = _ := by simp [Nat.mul_comm]
    exact Nat.le_of_mul_le_mul_right hx (by omega)
  have hpart : good.card + bad.card = Fintype.card G.Tuple := by
    exact (Finset.card_filter_add_card_filter_not _).trans (Finset.card_univ)
  have hbad : bad.card ≤ ((G.cyclic hd).violations z).card := by
    refine Finset.card_le_card_of_injOn G.edge ?_ G.edge_inj.injOn
    intro t ht
    exact Instance.mem_violations.mpr (mem_filter.mp ht).2
  omega

end Blocks
end
end QSat

