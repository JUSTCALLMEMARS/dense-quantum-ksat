import QSat.Evaluation
import QSat.RankTrials
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Full column rank as a finite list of polynomial nonzero tests (§4.1).
The determinant of B*A is a linear combination of maximal minors. At each
witness word we may use its conjugate transpose as the *constant* matrix B.
Conjugation is never applied to a polynomial variable. -/
namespace QSat
open Finset Matrix MvPolynomial
open scoped Matrix ComplexOrder Classical
noncomputable section
namespace RankPolynomial
variable {Ω σ I : Type*} [Fintype I] {d A : ℕ}
variable (u : Ω → σ → ℂ) (M : Matrix I (Fin d) (MvPolynomial σ ℂ))

def value (w : Ω) := M.map (eval (u w))
def full (w : Ω) := LinearMap.ker (value u M w).mulVecLin = ⊥

def witness (w : Ω) : MvPolynomial σ ℂ := (((value u M w)ᴴ.map C) * M).det

private theorem eval_witness (w t : Ω) : eval (u w) (witness u M t) =
    ((value u M t)ᴴ * value u M w).det := by
  rw [witness,RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply,Matrix.mul_apply,value]

private theorem square_full (N : Matrix (Fin d) (Fin d) ℂ) :
    N.det ≠ 0 ↔ LinearMap.ker N.mulVecLin = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  change N.det ≠ 0 ↔ Function.Injective N.mulVec
  rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

theorem self_detect (w : Ω) : eval (u w) (witness u M w) ≠ 0 ↔ full u M w := by
  rw [eval_witness,square_full,Matrix.ker_mulVecLin_conjTranspose_mul_self]
  rfl

theorem full_of_witness {w t : Ω} (h : eval (u w) (witness u M t) ≠ 0) : full u M w := by
  rw [eval_witness,square_full,LinearMap.ker_eq_bot] at h
  apply LinearMap.ker_eq_bot.mpr
  intro x y he
  apply h
  change ((value u M t)ᴴ * value u M w) *ᵥ x = ((value u M t)ᴴ * value u M w) *ᵥ y
  simp only [←Matrix.mulVec_mulVec]
  exact congrArg _ he

theorem degree_witness (h : ∀ i j, (M i j).totalDegree ≤ A) (w : Ω) :
    (witness u M w).totalDegree ≤ d*A := by
  let N := ((value u M w)ᴴ.map C) * M
  have hd (i j : Fin d) : (N i j).totalDegree ≤ A := by
    change (∑ a, C _ * M a j).totalDegree ≤ A
    apply totalDegree_finsetSum_le
    intro a _
    exact (totalDegree_mul ..).trans (by simpa using h a j)
  change N.det.totalDegree ≤ _
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro π _
  have hs : ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ ℂ).totalDegree = 0 := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial σ ℂ),totalDegree_C]
  apply (totalDegree_mul ..).trans
  rw [hs,zero_add]
  apply (totalDegree_finsetProd ..).trans
  exact (sum_le_sum (s := univ) (fun j _ => hd (π j) j)).trans_eq (by simp)

variable {K : Type*} [Fintype K] {J : K → Type*} [∀ t, Fintype (J t)]
variable (T : (t : K) → Matrix (J t) (Fin d) (MvPolynomial σ ℂ))

def simultaneous (w : Ω) := ∀ t, full u (T t) w
def productWitness (v : Ω) : MvPolynomial σ ℂ := ∏ t, witness u (T t) v

theorem detect_iff (w : Ω) : simultaneous u T w ↔ ∃ v, eval (u w) (productWitness u T v) ≠ 0 := by
  constructor
  · intro h
    refine ⟨w,?_⟩
    rw [productWitness,map_prod]
    exact prod_ne_zero_iff.mpr (fun t _ => (self_detect u (T t) w).2 (h t))
  · rintro ⟨v,h⟩ t
    rw [productWitness,map_prod] at h
    exact full_of_witness u _ (prod_ne_zero_iff.mp h t (mem_univ _))

theorem product_degree (h : ∀ t i j, ((T t) i j).totalDegree ≤ A) (v : Ω) :
    (productWitness u T v).totalDegree ≤ Fintype.card K * (d*A) :=
  (totalDegree_finsetProd ..).trans ((sum_le_sum (s := univ) (fun t _ => degree_witness u _ (h t) v)).trans_eq (by simp))

end RankPolynomial
end
end QSat
