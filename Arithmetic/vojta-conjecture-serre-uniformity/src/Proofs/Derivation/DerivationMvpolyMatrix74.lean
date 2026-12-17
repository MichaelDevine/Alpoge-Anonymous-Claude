module
public import Proofs.Derivation.DerivationMvpolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
open MvPolynomial

theorem aux_lem_14643 : derivationMvpolyDetDef_2 := by
  intro ι _ _ T ρ
  refine ⟨fun k => ∑ l, (mvpolyMatrixFinsetDef_7 T ρ).adjugate l k • pderiv (l : ι), fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (mvpolyMatrixFinsetDef_7 T ρ)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (mvpolyMatrixFinsetDef_7 T ρ).adjugate l k • pderiv (l : ι)) (ρ j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [mvpolyMatrixFinsetDef_7, mul_comm] using h
  · simpa [mvpolyMatrixFinsetDef_7, mul_comm, hkj, Ne.symm hkj] using h

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
