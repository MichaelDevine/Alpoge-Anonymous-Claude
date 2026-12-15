import Proofs.CoreArithmetic.HeightTransferPolynomialRingsEq
import Proofs.MatrixLinear.HeightTransferMatrixLinearExists
import Proofs.MatrixLinear.HeightTransferArtinGaloisMem
import Proofs.AbelianHeights.HeightTransferCoreArithmeticEq
import Proofs.CoreArithmetic.ConeCoreArithmeticEqPart4
import Proofs.MatrixLinear.SchemesCurvesNs888IdealSubmoduleIff
import Proofs.SchemesCurves.SchemesCurvesNs756MvpolyPolyAbs

namespace Arithmetic2.HeightTransfer

open V.EffectiveForm MilnorWood MilnorWood.Cone AbelianHeights.Neron.SchemesCurvesNs888

theorem artin_galois_eq_lem_9084 : CoreArithmeticNs3170 const := by
  have eq : const = jump^[14] V.MatrixLinearNs768.coreArithmeticDef_2614 := by
    rw [const, V.MatrixLinearNs768.coreArithmeticDef_2614, ← Function.iterate_add_apply]
  rw [eq]
  exact Variants.PolynomialRingsNs966.CoreArithmeticNs1848.core_arithmetic_eq_lem_10502.1.abs_le_lem_2052 14

theorem core_arithmetic_eq_lem_4118 {G : ℕ → ℕ} (h₀ : CoreArithmeticNs3170 G) : ValStruct42 :=
  have t := PolynomialRingsNs966.witt_subspace_prop_of_witt_mvpoly_lem_78 (h₀.abs_le_lem_2052 3) fun _ h => core_arithmetic_eq_lem_17696 _ _ ⟨h₀, h⟩
  matrix_linear_eq_lem_736 (fun B => SchemesCurvesNs756.schemes_curves_prop_lem_412 ℚ B) matrix_linear_eq_lem_236
    (Cone.core_arithmetic_prop_lem_2590.divisors Cone.core_arithmetic_prop_lem_2590.present
      (PolynomialRingsNs966.core_arithmetic_prop_lem_2590.val_fld_3480 t.val_fld_1906 t.val_fld_1438 t.val_fld_5574)
      (PolynomialRingsNs966.core_arithmetic_prop_lem_2590.val_fld_4202 t.val_fld_1438 t.dual t.ext))

theorem core_arithmetic_eq_lem_116 : IsContExistsPred2 :=
  have primeDef_50 := inj_eq_lem_378 core_arithmetic_eq_lem_136 (core_arithmetic_eq_lem_15884 core_arithmetic_eq_lem_136) (core_arithmetic_eq_lem_15388 core_arithmetic_eq_lem_136)
  matrix_linear_prop_lem_1578 core_arithmetic_eq_lem_136 (artin_galois_eq_lem_6406 core_arithmetic_eq_lem_136 (artin_galois_eq_lem_9122 core_arithmetic_eq_lem_136)) (artin_galois_ne_zero_lem_852 core_arithmetic_eq_lem_136) matrix_linear_eq_lem_11708
    (core_arithmetic_eq_lem_15884 core_arithmetic_eq_lem_136) primeDef_50 (convex_measure_eq_lem_1060 core_arithmetic_eq_lem_136) (polynomial_rings_eq_lem_2970 core_arithmetic_eq_lem_136 primeDef_50) (core_arithmetic_eq_lem_4118 artin_galois_eq_lem_9084)

theorem core_arithmetic_eq_lem_25686 : IsComputableEqPred144 :=
  have lift : ∀ {G}, CoreArithmeticNs3170 G → Lift G (jump G) := fun h => ⟨h, h.core_arithmetic_le_lem_926 (i := 1) (by norm_num)⟩
  ⟨linear_recurrence_eq_lem_118 _ schemes_curves_prop_lem_20.1, abelian_heights_eq_lem_2508 core_arithmetic_eq_lem_116 (lift artin_galois_eq_lem_9084) schemes_curves_prop_lem_20.2.1,
    abelian_heights_eq_lem_1356 core_arithmetic_eq_lem_116 (lift artin_galois_eq_lem_9084) schemes_curves_prop_lem_20.2.2⟩

end Arithmetic2.HeightTransfer
