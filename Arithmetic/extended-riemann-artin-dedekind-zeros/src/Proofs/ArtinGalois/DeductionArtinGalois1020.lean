import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12

namespace Deduction

namespace ArtinGaloisNs1706

namespace ArtinGaloisNs86

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

abbrev artinGaloisDef_1020 (ψ : Gal(L/K) →* ℂˣ) : IntermediateField K L :=
  IntermediateField.fixedField ψ.ker

def galoisDef_4 (ψ : Gal(L/K) →* ℂˣ) : Gal(↥(artinGaloisDef_1020 ψ)/K) →* ℂˣ :=
  (QuotientGroup.lift ψ.ker ψ le_rfl).comp
    (IsGalois.normalAutEquivQuotient ψ.ker).symm.toMonoidHom

theorem artin_galois_eq_lem_6578 (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) :
    galoisDef_4 ψ (AlgEquiv.restrictNormalHom (artinGaloisDef_1020 ψ) σ) = ψ σ := by
  have h : (IsGalois.normalAutEquivQuotient ψ.ker).symm
      (AlgEquiv.restrictNormalHom (artinGaloisDef_1020 ψ) σ) = (QuotientGroup.mk σ : Gal(L/K) ⧸ ψ.ker) := by
    rw [MulEquiv.symm_apply_eq, IsGalois.normalAutEquivQuotient_apply]
  simp only [galoisDef_4, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h]
  rfl

theorem inj_eq_lem_110 (ψ : Gal(L/K) →* ℂˣ) : Function.Injective (galoisDef_4 ψ) := by
  have hl : Function.Injective (QuotientGroup.lift ψ.ker ψ le_rfl) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [QuotientGroup.eq_one_iff]
      simpa using hx
  exact hl.comp (MulEquiv.injective _)

end

end ArtinGaloisNs86

end ArtinGaloisNs1706

end Deduction
