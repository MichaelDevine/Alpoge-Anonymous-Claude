import Proofs.WittSubspace.MatrixLinearNs2646PolynomialRingsNs1832
import Proofs.MatrixLinear.WittSubspaceNs66MatrixLinearEq

noncomputable section
namespace Arithmetic2.Variants.PointBounds.MatrixLinearNs2646
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66

namespace PolynomialRingsNs1832

variable {F E γ σ : Type} [Field F] [Field E] [Algebra F E] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))

omit [Fintype σ] [DecidableEq σ] in
theorem witt_subspace_eq_lem_1732 (π : E →ₗ[F] F) (c : γ → F) (t : Fin s → F) (ϑ : F) (w : γ ⊕ Fin s → E)
    (l : σ ⊕ Fin r) :
    π (𝒮.polynomialRingsDef_630 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w l) =
      𝒮.polynomialRingsDef_630 c t ϑ (π ∘ w) l := by
  rw [MatrixLinearNs1162.sum_eq_lem_216, MatrixLinearNs1162.sum_eq_lem_216 (z := π ∘ w), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (Pi.single k 1 : γ ⊕ Fin s → E) = algebraMap F E ∘ Pi.single k 1 := by
    funext k'
    simp [Pi.single_apply, apply_ite (algebraMap F E)]
  rw [h, MatrixLinearNs1162.matrix_linear_eq_lem_2714, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm,
    Function.comp_apply]

omit [DecidableEq σ] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_588 (π : E →ₗ[F] F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {c : γ → F} {t : Fin s → F}
    {ϑ : F} (w : γ → E)
    (h : 𝒮.IsDerivSumEqZeroPred2 ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w) :
    𝒮.IsDerivSumEqZeroPred2 ρ c t ϑ (π ∘ w) := by
  intro i
  have h' := congrArg π (h i)
  rw [map_zero, map_sum] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.artinGaloisDef_50 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) =
      fun l => (algebraMap F E).toIntAlgHom (𝒮.artinGaloisDef_50 c t ϑ l) :=
    funext fun l => MatrixLinearNs1162.matrix_linear_eq_lem_8134 𝒮 _ c t ϑ l
  have hw : π ∘ Sum.elim w (0 : Fin s → E) = Sum.elim (π ∘ w) 0 := by
    funext k
    cases k <;> simp
  have hA : MvPolynomial.aeval (𝒮.artinGaloisDef_50 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ))
      (pderiv l (ρ i)) = algebraMap F E (MvPolynomial.aeval (𝒮.artinGaloisDef_50 c t ϑ) (pderiv l (ρ i))) := by
    rw [hc]
    exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  have hL : π (𝒮.polynomialRingsDef_630 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim w 0) l) =
      𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (π ∘ w) 0) l := by
    rw [witt_subspace_eq_lem_1732, hw]
  rw [hA, MatrixLinearNs1162.matrix_linear_eq_lem_8134, ← mul_assoc ((algebraMap F E) _), ← map_mul, ← Algebra.smul_def,
    map_smul, hL, smul_eq_mul, mul_assoc]

end PolynomialRingsNs1832

theorem polynomial_rings_eq_lem_3398 : PolynomialRingsNs1832 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 ρ π c t ϑ =>
  ⟨fun w l => PolynomialRingsNs1832.witt_subspace_eq_lem_1732 𝒮 π c t ϑ w l, fun w h => PolynomialRingsNs1832.polynomial_rings_prop_of_mvpoly_poly_lem_588 𝒮 π ρ w h⟩

end Arithmetic2.Variants.PointBounds.MatrixLinearNs2646
