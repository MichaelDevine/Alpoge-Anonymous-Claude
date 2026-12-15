module
public import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisStruct652
public import Proofs.CoreArithmetic.GeneratedCotangentCoeffEqMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Field F] {T : Finset ι} {x : ι → F} {w : ι → MvPowerSeries T F}
  {r d : ℕ}

theorem polynomial_rings_prop_of_deriv_sum_lem [CharZero F] (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (h_le_hyp_6934 : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_step_hyp_7622 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (h_mem_hyp_1606 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t f))
    (ψ : polynomialRingsDef_1004 x w →ₐ[F] artinGaloisDef_1238 Φ w wittSubspaceDef_1026)
    (hψ : ∀ f, (ψ f : ArtinGaloisStruct652 F d) = algebraMap _ (ArtinGaloisStruct652 F d) (Φ f))
    (g : polynomialRingsDef_1004 x w)
    (hg : ∀ j, ∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t (g : MvPowerSeries T F) = 0) :
    ψ g = algebraMap (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026)
      (algebraMap F (AlgebraicClosure F)
        (MvPowerSeries.constantCoeff (g : MvPowerSeries T F))) := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hD : ∀ j, MvPowerSeries.pderiv j (Φ (g : MvPowerSeries T F)) = 0 := fun j => by
    rw [h_mem_hyp_1606, hg j, map_zero]
  have hc := coeff_eq_of_mvpoly_poly_lem_234 (Φ (g : MvPowerSeries T F)) hD
  rw [h_step_hyp_7622] at hc
  apply Subtype.ext
  rw [hψ, hc, ← IsScalarTower.algebraMap_apply]
  rfl

end Corollaries.GeneratedCotangent
