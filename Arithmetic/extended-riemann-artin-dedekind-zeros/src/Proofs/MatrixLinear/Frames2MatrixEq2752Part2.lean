module

public import Proofs.WittSubspace.Frames2WittSubspaceNs1136Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 ArtinDedekindLSeries.WittSubspaceNs408

private theorem matrix_eq_lem_2752 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

private def matrixLinearDef_1044 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B} (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem matrix_det_sum_eq_lem_12 : IsMatrixNePred := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x IsConvexMeasureExistsPred82 hL
  have hE : MatrixLinearNs1134 (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) =
        fun ω => matrixLinearDef_1044 hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← matrix_eq_lem_2752]
      rfl
    rw [key]
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 IsConvexMeasureExistsPred82 _
  have coreArithmeticDef_2274 : ∀ y, MatrixLinearNs1650.artin_galois_eq_lem_1890 (ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _, CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _, ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 _, ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 _,
    fun y => by rw [coreArithmeticDef_2274, coreArithmeticDef_2274], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) IsConvexMeasureExistsPred82 hE (hL i)
  rw [matrix_eq_lem_2752] at hp
  rw [coreArithmeticDef_2274]
  convert MatrixLinearNs1650.MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 (ξ Z (L i * Matrix.transvection a b (c : WittSubspaceNs46 p)) (x i)) hε.le using 2

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
