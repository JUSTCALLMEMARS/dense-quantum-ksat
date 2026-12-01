import QSat.Classical
import QSat.Sampling
import Mathlib.Data.Nat.Choose.Bounds

/-! # The independent diagonal construction of §6.3 -/
namespace QSat
open Finset
open scoped Classical BigOperators
noncomputable section
namespace DiagonalLower
variable {n b r d s : ℕ}

/-- Two disjoint ordinary blocks have size b. The rare vertices start at 2b. -/
private def side (h : 2*b+r ≤ n) (j : Bool) : Fin b ↪ Fin n where
  toFun i := ⟨if j then b+i.val else i.val,by split <;> omega⟩
  inj' := by intro a c he; have := congrArg Fin.val he; cases j <;> apply Fin.ext <;> simpa using this

private def rareVertex (h : 2*b+r ≤ n) : Fin r ↪ Fin n where
  toFun a := ⟨2*b+a.val,by omega⟩
  inj' := by intro a c he; apply Fin.ext; simpa using congrArg Fin.val he

private theorem separated (h : 2*b+r ≤ n) (a : Fin r) (j : Bool) (i : Fin b) :
    rareVertex h a ≠ side h j i := by
  intro he
  have hh := congrArg Fin.val he
  change 2*b+a.val = (if j then b+i.val else i.val) at hh
  split at hh <;> omega

private def edge (h : 2*b+r ≤ n) (a : Fin r) (j : Bool) (T : Finset (Fin b)) :=
  insert (rareVertex h a) (T.map (side h j))

private theorem rare_mem (h : 2*b+r ≤ n) (a a' : Fin r) (j : Bool) (T : Finset (Fin b)) :
    rareVertex h a' ∈ edge h a j T ↔ a' = a := by
  have hn : rareVertex h a' ∉ T.map (side h j) := by
    rintro hv
    obtain ⟨i,_,he⟩ := mem_map.mp hv
    exact separated h a' j i he.symm
  simp [edge,hn]

private theorem edge_card (h : 2*b+r ≤ n) (a : Fin r) (j : Bool) (T : Finset (Fin b)) :
    (edge h a j T).card = T.card+1 := by
  have hx : rareVertex h a ∉ T.map (side h j) := by
    intro hv
    obtain ⟨i,_,he⟩ := mem_map.mp hv
    exact separated h a j i he.symm
  simp [edge,hx]

private def color (hd : 2 ≤ d) (j : Bool) : Fin d := ⟨if j then 1 else 0,by split <;> omega⟩

def instanceOf (hd : 2 ≤ d) (h : 2*b+r ≤ n) (s : ℕ) : ClassicalCSP (Fin n) (s+1) d where
  forbidden e x := ∃ (a : Fin r) (j : Bool) (T : Finset (Fin b)), T.card = s ∧
    edge h a j T = e ∧ ∃ v : e, x v ≠ color hd j
  absent e ha _ := by
    rintro ⟨a,j,T,hT,rfl,_⟩
    have hc := edge_card h a j T
    rw [hT] at hc
    rcases ha with hx|hx
    · simp [hx] at hc
    · omega

theorem distance_bound (hd : 2 ≤ d) (h : 2*b+r ≤ n) :
    r * b.choose s ≤ (instanceOf hd h s).diagonal.distance := by
  let F := instanceOf hd h s
  obtain ⟨z,hz⟩ := F.diagonal.distance_attained (by omega)
  obtain ⟨v,hv⟩ := F.round z
  let j (a : Fin r) := decide (v (rareVertex h a) = color hd false)
  have hj (a : Fin r) : v (rareVertex h a) ≠ color hd (j a) := by
    by_cases he : v (rareVertex h a) = color hd false
    · simp [j,he,color,Fin.ext_iff]
    · simp [j,he]
  let S := (univ : Finset (Fin b)).powersetCard s
  let f (x : Fin r × S) := edge h x.1 (j x.1) x.2.val
  have hfail (x : Fin r × S) : f x ∈ F.diagonal.violations z := by
    apply Instance.mem_violations.mpr
    intro hp
    exact hv _ hp ⟨x.1,j x.1,x.2.val,(mem_powersetCard.mp x.2.2).2,rfl,
      ⟨rareVertex h x.1,(rare_mem _ _ _ _ _).2 rfl⟩,hj _⟩
  have hi : Function.Injective f := by
    rintro ⟨a,T⟩ ⟨a',T'⟩ he
    have hrare := (rare_mem h a a (j a) T.val).2 rfl
    change edge h a (j a) T.val = edge h a' (j a') T'.val at he
    rw [he] at hrare
    have haa := (rare_mem ..).1 hrare
    subst a'
    have erase (W : Finset (Fin b)) : (edge h a (j a) W).erase (rareVertex h a) = W.map (side h (j a)) := by
      apply erase_insert
      intro hm
      obtain ⟨i,_,hh⟩ := mem_map.mp hm
      exact separated h a (j a) i hh.symm
    have hh := congrArg (fun E : Finset (Fin n) => E.erase (rareVertex h a)) he
    simp only [erase,Finset.map_inj] at hh
    exact Prod.ext rfl (Subtype.ext hh)
  have hcount := Fintype.card_le_of_injective (fun x : Fin r × S => (⟨f x,hfail x⟩ : F.diagonal.violations z))
    (fun _ _ he => hi (congrArg Subtype.val he))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,hz] at hcount
  simpa only [S,card_powersetCard,card_univ,Fintype.card_fin] using hcount

theorem rejection_bound (hd : 2 ≤ d) (h : 2*b+r ≤ n) (hn : 0 < n) {q : ℕ} (hq : q ≤ n) :
    (instanceOf hd h s).diagonal.rejectProb q ≤ (q:ℝ)*r/n := by
  let F := instanceOf hd h s
  let R := (univ : Finset (Fin r)).map (rareVertex h)
  have hacc (C : Finset (Fin n)) (_ : C ∈ Instance.samples _ q) (hc : (C ∩ R).card < 1) : F.diagonal.Accepts C := by
    apply (F.accepts_iff _).2
    refine ⟨fun _ => color hd false,?_⟩
    rintro e he ⟨a,j,T,_,rfl,_⟩
    have ht : (C ∩ R).Nonempty := ⟨rareVertex h a,mem_inter.mpr ⟨he ((rare_mem ..).2 rfl),mem_map.mpr ⟨a,mem_univ _,rfl⟩⟩⟩
    exact (Nat.not_lt_of_ge (card_pos.mpr ht)) hc
  simpa [F,R] using rejection_le_rare F.diagonal R (by decide : 0 < 1) (by simpa using hn) (by simpa using hq) hacc

def J (s : ℕ) : ℝ := 6^s * s.factorial + 1

/-- Uniform in all sufficiently large n, with exactly the constant J of §6.3. -/
theorem construction {s d : ℕ} (hs : 0 < s) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1/(4*J s))
    (n : ℕ) (hn : 6*(s+1) ≤ n) (hnε : 1/ε ≤ n) :
    ∃ F : ClassicalCSP (Fin n) (s+1) d, F.diagonal.Far ε ∧
      ∀ q : ℕ, q ≤ n → F.diagonal.rejectProb q ≤ J s * q * ε := by
  let b := n/3
  let H := b.choose s
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs' : s ≤ b := by dsimp [b]; omega
  have hH : (0:ℝ) < H := by exact_mod_cast Nat.choose_pos hs'
  let A : ℝ := 6^s*s.factorial
  have hA : 0 < A := by dsimp [A]; positivity
  have hJ : 0 < J s := by unfold J; positivity
  have hbase : (n:ℝ) ≤ 6*((b+1-s:ℕ):ℝ) := by exact_mod_cast (show n ≤ 6*(b+1-s) by dsimp [b]; omega)
  have hpow : (n:ℝ)^s ≤ A*H := by
    have h := (div_le_iff₀ (by positivity)).mp (Nat.pow_le_choose (α := ℝ) s b)
    have h' := pow_le_pow_left₀ hn'.le hbase s
    rw [mul_pow] at h'
    dsimp [A,H]
    nlinarith only [h',mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 6^s by positivity)]
  let r := ⌈ε*(n:ℝ)^(s+1)/H⌉₊
  have hr₁ : ε*(n:ℝ)^(s+1) ≤ r*H := (div_le_iff₀ hH).mp (Nat.le_ceil _)
  have hr₂ : (r:ℝ) ≤ J s*ε*n := by
    have hv : ε*(n:ℝ)^(s+1)/H ≤ A*ε*n := by
      apply (div_le_iff₀ hH).2
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right hpow (mul_nonneg hε.le hn'.le)]
    have h := Nat.ceil_lt_add_one (show 0 ≤ ε*(n:ℝ)^(s+1)/H by positivity)
    have h1 := (div_le_iff₀ hε).mp hnε
    change (r:ℝ) ≤ (A+1)*ε*n
    dsimp only [r]
    linarith
  have hsize : 2*b+r ≤ n := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*J s)).mp hsmall
    have hr : 4*r ≤ n := by exact_mod_cast (show 4*(r:ℝ) ≤ n by nlinarith only [hr₂,mul_le_mul_of_nonneg_right h hn'.le])
    dsimp [b]; omega
  refine ⟨instanceOf hd hsize s,?_,?_⟩
  · change ε*(Fintype.card (Fin n):ℝ)^(s+1) ≤ _
    rw [Fintype.card_fin]
    exact hr₁.trans (by exact_mod_cast distance_bound (s := s) hd hsize)
  · intro q hq
    apply (rejection_bound (s := s) hd hsize (by omega) hq).trans
    apply (div_le_iff₀ hn').2
    nlinarith only [mul_le_mul_of_nonneg_left hr₂ (Nat.cast_nonneg q : (0:ℝ) ≤ q)]

end DiagonalLower
end
end QSat
