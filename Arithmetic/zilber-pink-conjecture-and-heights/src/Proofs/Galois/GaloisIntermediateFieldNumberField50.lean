import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs428

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

abbrev intermediateFieldDef_47 (ψ : Gal(L/K) →* ℂˣ) : IntermediateField K L :=
  IntermediateField.fixedField ψ.ker

def galoisSubgroupComplexDef (ψ : Gal(L/K) →* ℂˣ) : Gal(↥(intermediateFieldDef_47 ψ)/K) →* ℂˣ :=
  (QuotientGroup.lift ψ.ker ψ le_rfl).comp
    (IsGalois.normalAutEquivQuotient ψ.ker).symm.toMonoidHom

theorem alg_hom_eq_of_complex_lem_4 (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) :
    galoisSubgroupComplexDef ψ (AlgEquiv.restrictNormalHom (intermediateFieldDef_47 ψ) σ) = ψ σ := by
  have h : (IsGalois.normalAutEquivQuotient ψ.ker).symm
      (AlgEquiv.restrictNormalHom (intermediateFieldDef_47 ψ) σ) = (QuotientGroup.mk σ : Gal(L/K) ⧸ ψ.ker) := by
    rw [MulEquiv.symm_apply_eq, IsGalois.normalAutEquivQuotient_apply]
  simp only [galoisSubgroupComplexDef, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h]
  rfl

theorem injective_of_complex_lem_2 (ψ : Gal(L/K) →* ℂˣ) : Function.Injective (galoisSubgroupComplexDef ψ) := by
  have hl : Function.Injective (QuotientGroup.lift ψ.ker ψ le_rfl) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [QuotientGroup.eq_one_iff]
      simpa using hx
  exact hl.comp (MulEquiv.injective _)

end

end AuxNs428

end AuxNs3766

end AuxNs288
