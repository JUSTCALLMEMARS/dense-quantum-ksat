import QSat.Blocks
import QSat.Sampling
import QSat.Statements

/-! # Proposition 6, including the order of quantifiers and the constant -/

namespace QSat
open Finset
noncomputable section

private def labelledBlocks {k s r : ℕ} [NeZero k] (hrs : r ≤ s) : Blocks k (k * s) where
  size i := if i = 0 then r else s
  vertex i a := finProdFinEquiv (i, a.castLE (by split <;> simp_all))
  group v := (finProdFinEquiv.symm v).1
  group_vertex i a := by simp
  vertex_inj i := by
    intro a b h
    have he := congrArg Prod.snd (finProdFinEquiv.injective h)
    exact Fin.ext (congrArg (fun x : Fin s => x.val) he)

private theorem tuple_count {k s r : ℕ} [NeZero k] (hrs : r ≤ s) :
    Fintype.card (labelledBlocks (k := k) hrs).Tuple = r * s ^ (k - 1) := by
  classical
  change Fintype.card ((i : Fin k) → Fin (if i = 0 then r else s)) = _
  simp only [Fintype.card_pi, Fintype.card_fin]
  rw [← Finset.mul_prod_erase _ _ (mem_univ (0 : Fin k)), if_pos rfl]
  congr 1
  calc
    _ = ∏ _i ∈ (univ : Finset (Fin k)).erase 0, s :=
      prod_congr rfl (fun i hi => if_neg (mem_erase.mp hi).1)
    _ = _ := by simp

theorem proposition6 {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) : DimensionLowerBound k d := by
  classical
  have : NeZero k := ⟨by omega⟩
  intro ε hε hεmax N
  let L := (k : ℝ) ^ k * ε
  have hL : 0 < L := by dsimp [L]; positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hLmax : 3 * L ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (k : ℝ) ^ k)).1 hεmax
    dsimp [L]
    linarith
  let s := max (N + 1) ⌈(k : ℝ) * d / L⌉₊
  have hs : 0 < s := lt_of_lt_of_le (Nat.succ_pos N) (le_max_left _ _)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hlarge : (k : ℝ) * d ≤ L * s := by
    have hh : (k : ℝ) * d / L ≤ s :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (show ⌈(k : ℝ) * d / L⌉₊ ≤ s from le_max_right _ _))
    simpa [mul_comm] using (div_le_iff₀ hL).mp hh
  have h1 : 1 ≤ L * s := by
    have : 1 ≤ (k : ℝ) * d := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast (show 1 ≤ k by omega)) (by exact_mod_cast (show 1 ≤ d by omega))
    linarith
  let r := ⌈2 * (L * s)⌉₊
  have hrlo : 2 * (L * s) ≤ r := Nat.le_ceil _
  have hrhi : (r : ℝ) ≤ 3 * (L * s) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (L * s))
    dsimp [r]
    linarith
  have hrs : r ≤ s := by
    have hh := mul_le_mul_of_nonneg_right hLmax hs'.le
    exact_mod_cast (show (r : ℝ) ≤ s by linarith)
  let G := labelledBlocks (k := k) hrs
  have hmin : 2 * k * d ≤ r := by exact_mod_cast (show 2 * (k : ℝ) * d ≤ r by linarith)
  have hgroup : ∀ i, 2 * k * d ≤ G.size i := by
    intro i
    change _ ≤ if i = 0 then r else s
    split_ifs
    · exact hmin
    · exact hmin.trans hrs
  have hd0 : 0 < d := by omega
  have hsn : s ≤ k * s := Nat.le_mul_of_pos_left _ (by omega)
  have hn : 0 < k * s := hs.trans_le hsn
  have hN : N ≤ k * s := (Nat.le_succ _).trans ((le_max_left _ _).trans hsn)
  refine ⟨k * s, hN, hn, G.cyclic hd0, ?_, G.rank_one hd0, ?_⟩
  · have hcount := G.distance_count hd0 hk hgroup
    rw [show Fintype.card G.Tuple = r * s ^ (k-1) from tuple_count hrs] at hcount
    have hreal : (r : ℝ) * s ^ (k - 1) ≤ 2 * (G.cyclic hd0).distance := by exact_mod_cast hcount
    have hpow : (s : ℝ) ^ k = s ^ (k - 1) * (s : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    change ε * (Fintype.card (Fin (k * s)) : ℝ) ^ k ≤ _
    rw [Fintype.card_fin, Nat.cast_mul, mul_pow, hpow]
    have hh := mul_le_mul_of_nonneg_right hrlo (by positivity : 0 ≤ (s : ℝ) ^ (k - 1))
    dsimp [L] at hh
    linarith
  · intro q hq hrej
    have hup := rejection_le_rare (G.cyclic hd0) G.rare hd0
      (by simpa using hn) (by simpa using hq)
      (fun C _ => G.accepts_few_rare hd0 C)
    have hrare : G.rare.card = r := by simp [G, labelledBlocks, Blocks.rare_card]
    rw [hrare, Fintype.card_fin, Nat.cast_mul] at hup
    have hp : (0 : ℝ) < k * s * d := by positivity
    have hreq := (le_div_iff₀ hp).mp (hrej.trans hup)
    have hpow : (k : ℝ) ^ k = (k : ℝ) ^ (k - 1) * k := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hrare' := mul_le_mul_of_nonneg_left hrhi (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    dsimp [L] at hrare'
    rw [hpow] at hrare'
    apply (div_le_iff₀ (by positivity)).2
    apply le_of_mul_le_mul_right (a := (k : ℝ) * s) _ (by positivity)
    linarith

end
end QSat

