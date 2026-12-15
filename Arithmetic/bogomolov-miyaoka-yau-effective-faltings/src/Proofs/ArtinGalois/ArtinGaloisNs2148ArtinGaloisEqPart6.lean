import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.PolynomialRings.PolynomialRingsExtendNsDisjointPolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsExtendNsExtendPolynomialRingsEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

theorem artin_galois_eq_lem_5008 : IsPolynomialRingsEqPred1034 := by
  intro K Ω _ _ _ _ M E
  refine ⟨fun h_le_hyp_9524 hE => ?_, fun _ x hx => ?_⟩
  · let : Algebra M E := (IntermediateField.inclusion h_le_hyp_9524).toRingHom.toAlgebra
    have : IsScalarTower K M E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.EssFiniteType K E := IntermediateField.essFiniteType_iff.mpr hE
    have := PolynomialRingsExtendNs.polynomial_rings_finite_lem_16 K M E
    exact IntermediateField.essFiniteType_iff.mp this
  · have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    obtain ⟨c, hc⟩ := PolynomialRingsExtendNs.polynomial_rings_mem_lem_168 x hx
    rw [← hc]
    exact c.2

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
