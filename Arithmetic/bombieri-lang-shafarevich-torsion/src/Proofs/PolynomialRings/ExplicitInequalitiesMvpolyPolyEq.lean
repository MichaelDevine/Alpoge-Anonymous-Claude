module
public import Proofs.MatrixLinear.ExplicitInequalitiesSpecialise

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open MvPolynomial

private theorem mvpoly_poly_eq_lem_2318 (c : Type) {ι B : Type} [CommRing B] (w : ι → B) :
    specialise c w =
      ((mapAlgHom (aeval w)).comp (sumAlgEquiv ℤ c ι).toAlgHom : _ →ₐ[ℤ] MvPolynomial c B) := by
  refine MvPolynomial.ringHom_ext (fun n => by simp) ?_
  rintro (i | i) <;> simp [specialise]

theorem mvpoly_poly_ideal_eq_lem_128 : IsMvpolyPolyEqPred102 := by
  intro c ι B _ w
  rw [mvpoly_poly_eq_lem_2318]
  change RingHom.ker ((mapAlgHom (aeval w)).comp (sumAlgEquiv ℤ c ι).toAlgHom) = _
  rw [← AlgHom.comap_ker, MvPolynomial.ker_mapAlgHom]
  change Ideal.comap _ (Ideal.map (IsScalarTower.toAlgHom ℤ (MvPolynomial ι ℤ) _) _) = _
  rw [← sumAlgEquiv_comp_rename_inr, ← Ideal.map_mapₐ, Ideal.comap_map_of_bijective]
  simpa using AlgEquiv.bijective (sumAlgEquiv ℤ c ι)

end Arithmetic2.AbelianHeights.ExplicitInequalities
