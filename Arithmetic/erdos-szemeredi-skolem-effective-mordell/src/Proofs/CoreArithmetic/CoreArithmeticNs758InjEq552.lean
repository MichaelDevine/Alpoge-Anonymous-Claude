module
public import Proofs.PolynomialRings.CoreArithmeticNs758MvpolyPolyIdeal

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88

theorem inj_eq_lem_552 : IsInjEqPred8 := by
  intro B K ι T L _ _ _ _ _ _ _ y j hj hf hr a c
  have hinj : Function.Injective
      (Algebra.TensorProduct.map j (AlgHom.id B (artin_galois_eq_lem_7100 B y c))) :=
    Module.Flat.rTensor_preserves_injective_linearMap j.toLinearMap hj
  refine comap_nonZeroDivisors_le_of_injective hinj ?_
  simpa using hr a c

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
