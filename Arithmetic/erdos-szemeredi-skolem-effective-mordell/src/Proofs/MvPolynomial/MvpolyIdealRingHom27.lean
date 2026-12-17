module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule39

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open MvPolynomial

private theorem mvpoly_alg_hom_lem_32 (c : Type) {ι B : Type} [CommRing B] (w : ι → B) :
    aux_sym_9076 c w =
      ((mapAlgHom (aeval w)).comp (sumAlgEquiv ℤ c ι).toAlgHom : _ →ₐ[ℤ] MvPolynomial c B) := by
  refine MvPolynomial.ringHom_ext (fun n => by simp) ?_
  rintro (i | i) <;> simp [aux_sym_9076]

theorem aux_lem_29932 : mvpolyRingHomAlgHomDef_16 := by
  intro c ι B _ w
  rw [mvpoly_alg_hom_lem_32]
  change RingHom.ker ((mapAlgHom (aeval w)).comp (sumAlgEquiv ℤ c ι).toAlgHom) = _
  rw [← AlgHom.comap_ker, MvPolynomial.ker_mapAlgHom]
  change Ideal.comap _ (Ideal.map (IsScalarTower.toAlgHom ℤ (MvPolynomial ι ℤ) _) _) = _
  rw [← sumAlgEquiv_comp_rename_inr, ← Ideal.map_mapₐ, Ideal.comap_map_of_bijective]
  simpa using AlgEquiv.bijective (sumAlgEquiv ℤ c ι)

end aux_sym_5167.aux_sym_6953.AuxNs3439
