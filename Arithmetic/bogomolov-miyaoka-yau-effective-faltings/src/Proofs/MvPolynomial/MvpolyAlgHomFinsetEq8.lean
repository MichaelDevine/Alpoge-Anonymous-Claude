module
public import Proofs.IntermediateField.IntermediateFieldLocalizationAlgHom
public import Proofs.MvPolynomial.MvpolyAlgHomEq2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open MvPolynomial

variable {ι F : Type} [Field F] {T : Finset ι} {x : ι → F} {w : ι → MvPowerSeries T F}
  {r d : ℕ}

theorem alg_hom_eq_of_mvpoly_sum_lem [CharZero F] (aux_sym_10735 : Fin (r + 1) → ι)
    (h_step_24890 : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_step_6692 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (h_step_20037 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_step_24890 j t * MvPowerSeries.pderiv t f))
    (ψ : subalgebraDef_28 x w →ₐ[F] intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)
    (hψ : ∀ f, (ψ f : localizationDef_14 F d) = algebraMap _ (localizationDef_14 F d) (Φ f))
    (g : subalgebraDef_28 x w)
    (hg : ∀ j, ∑ t, h_step_24890 j t * MvPowerSeries.pderiv t (g : MvPowerSeries T F) = 0) :
    ψ g = algebraMap (AlgebraicClosure F) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)
      (algebraMap F (AlgebraicClosure F)
        (MvPowerSeries.constantCoeff (g : MvPowerSeries T F))) := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hD : ∀ j, MvPowerSeries.pderiv j (Φ (g : MvPowerSeries T F)) = 0 := fun j => by
    rw [h_step_20037, hg j, map_zero]
  have hc := eq_of_mvpoly_lem_176 (Φ (g : MvPowerSeries T F)) hD
  rw [h_step_6692] at hc
  apply Subtype.ext
  rw [hψ, hc, ← IsScalarTower.algebraMap_apply]
  rfl

end AuxNs3019.AuxNs4389
