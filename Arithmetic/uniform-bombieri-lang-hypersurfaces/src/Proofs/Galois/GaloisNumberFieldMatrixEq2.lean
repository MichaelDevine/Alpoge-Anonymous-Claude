module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem alg_hom_eq_lem_188 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [IsGalois ℚ L] (a₀ a : F →+* L) : ∃ t : L ≃ₐ[ℚ] L, (t : L →+* L).comp a₀ = a := by
  let e := a₀.toRatAlgHom.equivFieldRange
  let φ : a₀.toRatAlgHom.fieldRange →ₐ[ℚ] L := a.toRatAlgHom.comp e.symm.toAlgHom
  refine ⟨AlgEquiv.ofBijective (φ.liftNormal L) (AlgHom.normal_bijective ℚ L L _), ?_⟩
  ext x
  have h := φ.liftNormal_commutes L (e x)
  simpa [φ, e] using h

end AuxNs3019.AuxNs273
