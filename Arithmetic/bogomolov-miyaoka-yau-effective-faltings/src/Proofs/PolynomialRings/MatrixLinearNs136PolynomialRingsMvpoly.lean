import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.WittSubspace.TensorLiouvilleTellNsPointArtinGaloisMem

noncomputable section

namespace Arithmetic2.MatrixLinearNs136
namespace PolynomialRingsNs130

open MvPolynomial Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24

theorem polynomial_rings_prop_of_mvpoly_poly_lem_100 {σ F : Type} [Fintype σ] [Field F] [CharZero F] (φ : F →+* F)
    (P : MvPolynomial (σ ⊕ Unit) ℤ) (c r : σ → ℚ) {t t' w w' : F} (ht : φ t = t')
    (h : ∑ j, aeval (Sum.elim (fun j => (c j : F)) fun _ => t) (pderiv (.inl j) P) * r j +
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t) (pderiv (.inr ()) P) * w = 0)
    (h' : ∑ j, aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inl j) P) * r j +
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) * w' = 0)
    (coeff_ne_zero_of_val_lem : aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) ≠ 0) : φ w = w' := by
  have hφ : ∀ Q : MvPolynomial (σ ⊕ Unit) ℤ, φ (aeval (Sum.elim (fun j => (c j : F)) fun _ => t) Q) =
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t') Q := fun Q => by
    rw [PolynomialRingsNs594.polynomial_rings_eq_of_mvpoly_poly_lem_142]
    refine congrArg (fun s => aeval s Q) (funext fun i => ?_)
    rcases i with j | u
    · simp
    · simp [ht]
  have h2 := congrArg φ h
  simp only [map_add, map_sum, map_mul, hφ, map_ratCast, map_zero] at h2
  have hd : aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) * (φ w - w') = 0 := by
    linear_combination h2 - h'
  exact sub_eq_zero.1 ((mul_eq_zero.1 hd).resolve_left coeff_ne_zero_of_val_lem)


end PolynomialRingsNs130
end Arithmetic2.MatrixLinearNs136
