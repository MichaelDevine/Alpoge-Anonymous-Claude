import Proofs.MatrixLinear.ArtinGaloisNs52PolynomialRingsLe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal Classical

theorem log_eq_lem_184 : IsMatrixLinearEqPred550 := by
  intro M _ A B
  refine ⟨A ∪ B ∪ Finset.image₂ (· * ·) A B, by intro a; simp +contextual, by intro a; simp +contextual,
    funext fun v => ?_⟩
  rw [Pi.add_apply, core_arithmetic_eq_lem_154, core_arithmetic_eq_lem_154, core_arithmetic_eq_lem_154, ← Real.log_mul (mvpoly_poly_le_lem_124 _ _).ne' (mvpoly_poly_le_lem_124 _ _).ne', ← NNReal.coe_mul]
  congr 2
  simp only [size, id, Finset.sup_union, Finset.sup_image₂_left, map_mul, NNReal.mul_sup, NNReal.sup_mul, mul_one,
    one_mul, ← NNReal.mul_finset_sup, ← NNReal.finset_sup_mul, sup_assoc]

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
