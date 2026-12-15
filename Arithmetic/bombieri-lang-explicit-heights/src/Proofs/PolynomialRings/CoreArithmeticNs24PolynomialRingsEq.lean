module
public import Proofs.ArtinGalois.CoreArithmeticNs24MvpolyPolyStruct188

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1170

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_258 {σ ν F : Type} [Fintype σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (w : σ ⊕ ν → F)
    (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hl : ∀ t, w (.inl t) = 0) (hs : ∀ i, ∑ l, w l * aeval x (pderiv l (ρ i)) = 0) (j : ν) :
    w (.inr j) = 0 := by
  have hmul : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec (w ∘ .inr) = 0 := by
    funext i
    have := hs i
    rw [Fintype.sum_sum_type] at this
    simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6 hmul) j

end PolynomialRingsNs1170

theorem polynomial_rings_eq_zero_lem_112 : MvpolyPolyStruct188 := by
  intro σ ν F _ _ _ _ _ ρ x v v' core_arithmetic_eq_lem_15176 hv'
  funext s l
  rw [← sub_eq_zero]
  have hl : ∀ t, (v s - v' s) (.inl t) = 0 := fun t => by
    simp [Pi.sub_apply, core_arithmetic_eq_lem_15176.2.2.1 s t, hv'.2.2.1 s t]
  have hs : ∀ i, ∑ l, (v s - v' s) l * aeval x (pderiv l (ρ i)) = 0 := fun i => by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, core_arithmetic_eq_lem_15176.2.2.2 s i, hv'.2.2.2 s i, sub_zero]
  rcases l with t | j
  · exact hl t
  · exact PolynomialRingsNs1170.polynomial_rings_eq_zero_of_mvpoly_poly_lem_258 ρ x _ core_arithmetic_eq_lem_15176.2.1 hl hs j

end Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
