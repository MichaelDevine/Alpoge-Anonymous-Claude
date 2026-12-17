import Proofs.NumberField.NumberFieldPlaceMvpoly16
import Proofs.NumberField.NumberFieldPlaceFinrankEq35

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs2633
open NumberField MvPolynomial

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

theorem finrank_alg_hom_of_mvpoly_lem {ι τ : Type} [Finite ι] (f : ι → MvPolynomial τ k) :
    AuxNs409.aux_decl_970 (fun i => map (algebraMap k F) (f i)) =
      Module.finrank k F * AuxNs409.aux_decl_970 f := by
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
  rw [AuxNs409.aux_decl_970, AuxNs409.aux_decl_970, h, Height.logHeight_comp_equiv, finrank_alg_hom_eq_lem_5]

end aux_sym_5167.AuxNs890.AuxNs2633
