module

public import Proofs.PolynomialRings.ArtinGaloisNs54ArtinGaloisGauss

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.ArtinGaloisNs54

open Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256

public theorem core_arithmetic_le_lem_2168 : PolynomialRingsStruct148 := by
  intro K _ _ ι μ w v _ core_arithmetic_eq_lem_15176 polynomial_rings_eq_lem_148
  have h_le_hyp_11758 : matrixLinearDef_1596 v ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (core_arithmetic_eq_lem_15176 k).1)
  have hAC : matrixLinearDef_1596 v ≤ (integralClosure (matrixLinearDef_1596 w) K).restrictScalars ℚ :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (core_arithmetic_eq_lem_15176 k).2)
  let toC : matrixLinearDef_1596 v →+* integralClosure (matrixLinearDef_1596 w) K :=
    { toFun := fun a => ⟨a, hAC a.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra (matrixLinearDef_1596 v) (gen w) := (Subalgebra.inclusion h_le_hyp_11758).toAlgebra
  haveI : FaithfulSMul (matrixLinearDef_1596 v) (gen w) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective h_le_hyp_11758)
  haveI : IsIntegrallyClosedIn (matrixLinearDef_1596 v) (gen w) := by
    refine isIntegrallyClosedIn_iff.mpr ⟨Subalgebra.inclusion_injective h_le_hyp_11758, fun {x} hx => ?_⟩
    have hxC : IsIntegral (integralClosure (matrixLinearDef_1596 w) K) (x : K) :=
      IsIntegral.map_of_comp_eq toC (algebraMap (gen w) K) (RingHom.ext fun _ => rfl) hx
    have hxB : IsIntegral (matrixLinearDef_1596 w) (x : K) :=
      isIntegral_trans (A := integralClosure (matrixLinearDef_1596 w) K) _ hxC
    exact ⟨⟨x, polynomial_rings_eq_lem_148 x x.2 hxB⟩, Subtype.ext rfl⟩
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn (matrixLinearDef_1596 v) (gen w)

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.ArtinGaloisNs54
