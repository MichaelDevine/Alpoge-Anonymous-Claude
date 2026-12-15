import Proofs.WittSubspace.AbelianHeightsStateNsMvpolyPolyFin
import Proofs.WittSubspace.WittSubspaceNs436InfPlaceProd

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.WittSubspaceNs436
open NumberField MvPolynomial

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

theorem finrank_eq_of_mvpoly_poly_lem_4 {ι τ : Type} [Finite ι] (f : ι → MvPolynomial τ k) :
    AbelianHeightsStateNs.coeffHeight (fun i => map (algebraMap k F) (f i)) =
      Module.finrank k F * AbelianHeightsStateNs.coeffHeight f := by
  have hinj : Function.Injective (algebraMap k F) := (algebraMap k F).injective
  let e : (Σ i, (map (algebraMap k F) (f i)).support) ≃ Σ i, (f i).support :=
    Equiv.sigmaCongrRight fun i =>
      Equiv.subtypeEquivRight fun m => by rw [support_map_of_injective _ hinj]
  have h : (fun p : Σ i, (map (algebraMap k F) (f i)).support =>
      (map (algebraMap k F) (f p.1)).coeff p.2) =
      (fun p : Σ i, (f i).support => algebraMap k F ((f p.1).coeff p.2)) ∘ e := by
    ext ⟨i, m⟩
    simp only [Function.comp_apply, coeff_map]
    rfl
  rw [AbelianHeightsStateNs.coeffHeight, AbelianHeightsStateNs.coeffHeight, h, Height.logHeight_comp_equiv, log_height_finrank_eq_lem_34]

end Arithmetic2.PolynomialRingsNs264.WittSubspaceNs436
