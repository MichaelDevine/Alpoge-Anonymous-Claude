import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.ArtinGalois.WMono

set_option autoImplicit false
namespace UniformPoints2.ArtinGaloisNs2980.W
open IntermediateField Set

theorem norm_exists_of_closed_lem (eta : UniformBounds.IsPolyEqPred8) (polynomial_rings_eq_lem_4454 : UniformPoints2.IsMvpolyPolyTotDegExistsPred38) : UniformPoints2.W.IsMvpolyPolyTotDegExistsPred16 := by
  classical
  rintro k K _ _ _ _ n s z θ T ⟨-, hz, top, hs, hT, MatrixLinearNs2180, h⟩
  have top' : adjoin (adjoin k (range z)) {θ} = ⊤ := restrictScalars_injective k (by
    rw [adjoin_adjoin_left, union_singleton, top]
    rfl)
  have : FiniteDimensional (adjoin k (range z)) K := by
    have := adjoin.finiteDimensional (hz.isAlgebraic_field.isAlgebraic θ).isIntegral
    rw [top'] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  refine ideal_exists_of_prime_lem polynomial_rings_eq_lem_4454 hz.1 hs eta top' T hT MatrixLinearNs2180 fun τ m => ?_
  obtain ⟨φ, schemesCurvesDef_408, q⟩ := h τ (by simpa only [Finset.mem_insert] using m)
  refine ⟨φ, schemesCurvesDef_408, fun O o => (le_mul_of_one_le_right' (UniformBounds.artin_galois_le_lem_100 _ O)).trans (q O o), fun O o => le_trans ?_ (q O o)⟩
  rw [map_mul]
  exact mul_le_mul' le_rfl (UniformBounds.val_le_lem_190 ![τ] O 0)
end UniformPoints2.ArtinGaloisNs2980.W
