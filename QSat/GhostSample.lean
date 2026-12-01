import QSat.Paired
import QSat.Coupling

/-! # Averaging the hidden word and the two independent vertex samples (§5.2) -/
namespace QSat
open Finset
open scoped BigOperators
noncomputable section
variable {V X Y : Type*} [Fintype V] [Nonempty V] {m : ℕ}

private theorem expect_pair [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 p, f p) = 𝔼 x : X, 𝔼 y : Y, f (x,y) := by
  simpa using expect_product (univ : Finset X) (univ : Finset Y) f

theorem expect_coordinate (i : Fin m) (f : V → ℝ) :
    (𝔼 y : Fin m → V, f (y i)) = 𝔼 a, f a := by
  let e := Equiv.funSplitAt i V
  calc
    _ = 𝔼 p, f p.1 := Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by rw [expect_pair]; simp

private def splitPair (w : Word m) :
    (Fin m → Bool → V) ≃ ((Fin m → V) × (Fin m → V)) where
  toFun Z := (fun i => Z i (w i), fun i => Z i (!(w i)))
  invFun p i b := if b = w i then p.1 i else p.2 i
  left_inv Z := by funext i b; cases b <;> cases h : w i <;> simp [h]
  right_inv p := by ext i <;> simp

omit [Nonempty V] in
private theorem averaged_pairs (w : Word m) (f : (Fin m → V) → (Fin m → V) → ℝ) :
    (𝔼 Z : Fin m → Bool → V, f (fun i => Z i (w i)) (fun i => Z i (!(w i)))) =
      𝔼 x : Fin m → V, 𝔼 y : Fin m → V, f x y := by
  calc
    _ = 𝔼 p : (Fin m → V) × (Fin m → V), f p.1 p.2 :=
      Fintype.expect_equiv (splitPair w) _ _ (fun _ => rfl)
    _ = _ := expect_pair _

theorem mean_scale [Fintype X] (c : ℝ) (f : X → ℝ) :
    (𝔼 x, c * f x) = c * 𝔼 x, f x := by
  simp only [Fintype.expect_eq_sum_div_card,← mul_sum]
  ring

theorem ghost_comparison (hm : 0 < m) (B : (Fin m → V) → V → ℝ) (C : ℝ)
    (h : ∀ Z : Fin m → Bool → V,
      (𝔼 w : Word m, ∑ i, B (fun j => Z j (w j)) (Z i (!(w i)))) ≤
        C * (1 + 𝔼 w : Word m, ∑ i, B (fun j => Z j (w j)) (Z i (w i)))) :
    (𝔼 x : Fin m → V, 𝔼 a : V, B x a) ≤
      C * (1/(m:ℝ) + 𝔼 x : Fin m → V, 𝔼 i : Fin m, B x (x i)) := by
  let g (x y : Fin m → V) := ∑ i, B x (y i)
  let f (x _y : Fin m → V) := ∑ i, B x (x i)
  have hg (w : Word m) := averaged_pairs w g
  have hf (w : Word m) := averaged_pairs w f
  have hu := expect_le_expect (s := univ) (fun Z _ => h Z)
  have hlin : ∀ (u : (Fin m → Bool → V) → ℝ),
      (𝔼 Z, C * (1 + u Z)) = C * (1 + 𝔼 Z, u Z) := by
    intro u
    rw [mean_scale]
    simp [expect_add_distrib]
  rw [hlin, expect_comm, expect_comm (s := (univ : Finset (Fin m → Bool → V)))] at hu
  change (𝔼 w : Word m, 𝔼 Z : Fin m → Bool → V, g (fun i => Z i (w i)) (fun i => Z i (!(w i)))) ≤
    C * (1 + (𝔼 w : Word m, 𝔼 Z : Fin m → Bool → V, f (fun i => Z i (w i)) (fun i => Z i (!(w i))))) at hu
  simp_rw [hg,hf] at hu
  simp only [expect_const,univ_nonempty] at hu
  have hy (x : Fin m → V) : (𝔼 y : Fin m → V, g x y) = (m:ℝ) * 𝔼 a, B x a := by
    dsimp [g]
    rw [expect_sum_comm]
    simp_rw [expect_coordinate]
    simp
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hx (x : Fin m → V) : (𝔼 y : Fin m → V, f x y) = (m:ℝ) * 𝔼 i : Fin m, B x (x i) := by
    simp [f,Fintype.expect_eq_sum_div_card]
    field_simp
  simp_rw [hy,hx,mean_scale] at hu
  apply le_of_mul_le_mul_left (a := (m:ℝ)) _ hm'
  calc
    _ ≤ _ := hu
    _ = _ := by field_simp

end
end QSat
