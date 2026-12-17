module

public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.AuxNs32

open MvPolynomial

variable {κ K ι : Type} [Field κ] [Field K] [Algebra κ K]

private theorem aeval_eval_of_mvpoly_lem_8 (z : ι → K) (x : K) (P : MvPolynomial (Option ι) κ) :
    (optionEquivLeft κ ι P).eval₂ (aeval z).toRingHom x =
      aeval (fun o : Option ι => o.elim x z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem aux_lem_30382 : mvpolyPolyCoeffDef_6 := by
  intro κ K ι _ _ _ _ z x g P hz hx hP aux_sym_8921 hPx
  let : Algebra (MvPolynomial ι κ) K := (aeval z).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial ι κ) K) :=
    algebraicIndependent_iff_injective_aeval.1 hz
  have hint : IsIntegral (MvPolynomial ι κ) x := by
    obtain ⟨p, hm, hp⟩ := hx
    refine ⟨p.map hz.aevalEquiv.symm.toRingHom, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (hz.aevalEquiv.apply_symm_apply s)
  have : Module.IsTorsionFree (MvPolynomial ι κ) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd hint (p := optionEquivLeft κ ι P) <| by
    rw [Polynomial.aeval_def]
    exact (aeval_eval_of_mvpoly_lem_8 z x P).trans hPx
  set W := minpoly (MvPolynomial ι κ) x
  set e := optionEquivLeft κ ι
  have h_step_43957 : P = e.symm W * e.symm Q := by
    apply e.injective
    simp [hQ]
  have h_step_30850 : e.symm W ≠ 0 := fun h => hP (by rw [h_step_43957, h, zero_mul])
  have h_step_17208 : e.symm Q ≠ 0 := fun h => hP (by rw [h_step_43957, h, mul_zero])
  have h_step_16 : (e.symm W).totalDegree ≤ g := by
    have := totalDegree_mul_of_isDomain h_step_30850 h_step_17208
    rw [← h_step_43957] at this
    omega
  refine ⟨W, minpoly.monic hint, ?_, fun k => ?_, minpoly.aeval _ x⟩
  · have := natDegree_optionEquivLeft κ (e.symm W)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this ▸ (degreeOf_le_totalDegree _ _).trans h_step_16
  · simpa [e] using (totalDegree_coeff_optionEquivLeft_le κ ι (e.symm W) k).trans h_step_16

end aux_sym_5167.V.aux_sym_7037.AuxNs32
