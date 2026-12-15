module
public import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolyDet

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
open MvPolynomial

theorem deriv_sum_eq_lem_38 : MvpolyPolyDetStruct2 := by
  intro ι _ _ T ρ
  refine ⟨fun k => ∑ l, (mvpolyPolyMatrixDef_160 T ρ).adjugate l k • pderiv (l : ι), fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (mvpolyPolyMatrixDef_160 T ρ)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (mvpolyPolyMatrixDef_160 T ρ).adjugate l k • pderiv (l : ι)) (ρ j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [mvpolyPolyMatrixDef_160, mul_comm] using h
  · simpa [mvpolyPolyMatrixDef_160, mul_comm, hkj, Ne.symm hkj] using h

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
