import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs3760
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem core_arithmetic_eq_lem_12084 (hV : IsConvexMeasureEqPred252) (h_step_hyp_50910 : ConvexMeasureNs2066) : CoreArithmeticNs3760 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_8766, -, -, -, zmodZmodDef_144, h_step_hyp_61964, -, -, -, -, -, -, -,
      hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz IsConvexMeasureExistsPred82 hp
  have h_step_hyp_21172 : 0 ≤ z α := S.prop_fld_598 _ hz
  obtain ⟨g, hg⟩ := h_step_hyp_8766 (Z α) (z α) π IsConvexMeasureExistsPred82 h_step_hyp_21172
  obtain ⟨fL, lL, matrixLinearDef_724, hL⟩ := S.prop_fld_586 (z α) hz j
  obtain ⟨y, polynomial_rings_eq_lem_7266, matrix_exists_lem_224, ny, ly⟩ := CoreArithmeticNs1618.artin_galois_ne_zero_lem_280 d (fL.matrix_linear_eq_lem_120 g) ξ
  refine ⟨y, polynomial_rings_eq_lem_7266, ly _ (CoreArithmeticNs1618.convex_measure_le_lem_210 lL g), ?_, ?_⟩
  · rw [d.convex_measure_eq_lem_2552 g fL] at matrix_exists_lem_224
    exact matrix_exists_lem_224.trans (mul_le_mul_of_nonneg_left matrixLinearDef_724 ξ.coe_nonneg)
  intro P hP E hE
  have h_eq_hyp_3170 := S.convex_measure_prop_lem_1608 P hP
  obtain ⟨PolynomialRingsNs1206, h_step_hyp_4904, h_step_hyp_7024⟩ := hL P hP
  have loc : Loc (MatrixLinearNs370.expDef (z α) 0) := ⟨_, MatrixLinearNs370.convex_measure_eventually_lem_32 (z α) 0⟩
  have h1 := h_step_hyp_61964 _ _ _ _ h_step_hyp_4904 (fun _ => loc) g
  have hoff : MatrixLinearNs2764 (convexMeasureDef_90 g fun _ : Unit => MatrixLinearNs370.expDef (z α) 0) (fun _ : Unit => Z α) π := by
    unfold MatrixLinearNs2764 convexMeasureDef_90
    simpa using hg
  have h_eq_hyp_8490 := zmodZmodDef_144 _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (TensorLiouvilleNs26.only α)
  have sum_ne_zero_of_abs_lem := h_step_hyp_50910 S (fun _ : Unit => Z α) P (fun u => convex_measure_eq_lem_1760 g (PolynomialRingsNs1206 u)) (E ∘ TensorLiouvilleNs26.only α)
      (S.val_fld_44 + π) p
    (Pi.single ((), j) 1) hP h_eq_hyp_8490 h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at sum_ne_zero_of_abs_lem
  have matrix_linear_le_lem_506 : g • S.ζ P PolynomialRingsNs1206 (Pi.single ((), j) 1) =
      S.ζ P (fun u => convex_measure_eq_lem_1760 g (PolynomialRingsNs1206 u)) (Pi.single ((), j) 1) :=
    h_eq_hyp_3170.zmod_eq_lem_226 PolynomialRingsNs1206 _ g h_step_hyp_4904.1
  have IsSchemesCurvesNeZeroPred10 : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ TensorLiouvilleNs26.only α) (Pi.single ((), j) 1) :=
    TensorLiouvilleNs26.witt_subspace_eq_lem_1662 h_eq_hyp_3170 hE.1 (α, j) 1
  have matrix_linear_le_lem_2338 : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← h_eq_hyp_3170.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.primeDef_126 P (ξ • A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (S.lift (z α) j)) =
      ξ • (A.res P).matrix_linear_eq_lem_120 g (A.primeDef_126 P (S.lift (z α) j)) := by
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, MatrixLinearNs110.convex_measure_eq_lem_7158]
  have t1 : dist (A.primeDef_126 P y) (A.primeDef_126 P (ξ • A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (S.lift (z α) j))) ≤ 2 :=
    ((MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).matrix_linear_eq_lem_120 g (A.primeDef_126 P (S.lift (z α) j)))
      (g • S.ζ P PolynomialRingsNs1206 (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ((A.res P).convex_measure_eq_lem_2734 g).dist_eq]
    exact h_step_hyp_7024
  have t2 : dist ((A.res P).matrix_linear_eq_lem_120 g (A.primeDef_126 P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤
      S.eL + S.coreArithmeticDef_620 (S.val_fld_44 + π + p) := by
    rw [IsSchemesCurvesNeZeroPred10]
    calc _ ≤ dist ((A.res P).matrix_linear_eq_lem_120 g (A.primeDef_126 P (S.lift (z α) j)))
          (g • S.ζ P PolynomialRingsNs1206 (Pi.single ((), j) 1)) +
          dist (g • S.ζ P PolynomialRingsNs1206 (Pi.single ((), j) 1))
              (S.ζ P (E ∘ TensorLiouvilleNs26.only α) (Pi.single ((), j) 1)) :=
          dist_triangle _ _ _
      _ ≤ S.eL + S.coreArithmeticDef_620 (S.val_fld_44 + π + p) := by
          exact add_le_add iso (by rw [matrix_linear_le_lem_506]; exact sum_ne_zero_of_abs_lem)
  calc dist (A.primeDef_126 P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.primeDef_126 P y) (A.primeDef_126 P (ξ • A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (S.lift (z α) j))) +
        dist (A.primeDef_126 P (ξ • A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) :=
        dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.coreArithmeticDef_620 (S.val_fld_44 + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, matrix_linear_le_lem_2338, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.coreArithmeticDef_620 (S.val_fld_44 + π + p)) + 2 := by ring

theorem core_arithmetic_eq_lem_14178 : IsCoreArithmeticEqPred2604 := fun hV _ h_step_hyp_50910 _ => core_arithmetic_eq_lem_12084 hV h_step_hyp_50910

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs3760
