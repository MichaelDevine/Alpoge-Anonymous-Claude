module
public import Proofs.PolynomialRings.PolynomialRingsNs806PolynomialRings614

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs806

open CoreArithmeticNs758

public theorem schemes_curves_eq_lem_3872 : PolynomialRingsStruct116 := by
  intro R K _ _ _ g F B _ _ _ _ π f i d matrix_eq_zero_lem_168 hd b
  let D' : Derivation ℤ B K := d.compAlgebraMap B
  have hD : ∀ x, D' x = d (algebraMap B K x) := fun _ => rfl
  have key := congrArg D'.liftKaehlerDifferential ((π.schemesCurvesDef_726 f).expand b)
  simp only [map_smul, map_sum, Derivation.liftKaehlerDifferential_comp_D, hD,
    ← IsScalarTower.algebraMap_apply, hd, Algebra.smul_def] at key
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at key
  exact mul_left_cancel₀ matrix_eq_zero_lem_168 (key.trans (mul_comm _ _))

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs806
