import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.MatrixLinear.CMvpolyPolyEq
set_option autoImplicit false

namespace UniformPoints2.MatrixLinearNs1628.C
theorem matrix_linear_mem_lem_1406 (core_arithmetic_eq_lem_4516 : UniformPoints2.C.IsSumExistsPred42) (abelian_heights_ne_zero_lem_392 : UniformPoints2.C.IsValIffPred24) (core_arithmetic_mem_lem_832 : UniformPoints2.C.IsPolynomialRingsExistsPred36) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_160 : UniformBounds.IsMatrixLinearExistsPred558) : UniformPoints2.C.MvpolyPolyStruct196 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E polynomial_rings_iff_lem_218 submoduleDef_184 artinGaloisDef_1418 μ c m0 al
  obtain ⟨𝒱, I, matrix_linear_eq_lem_8260, un, hU⟩ := abelian_heights_ne_zero_lem_392 k K M σ z D y E polynomial_rings_iff_lem_218 submoduleDef_184 artinGaloisDef_1418 μ
  have rr := (matrix_linear_iff_lem_1256 k K polynomial_rings_iff_lem_218.fg σ z D polynomial_rings_iff_lem_218).1 μ
  have := (matrix_linear_eq_lem_8260 I (.inl rfl)).1.1
  obtain ⟨m, l, p, q, r⟩ := matrix_linear_prop_of_matrix_lem (R := UniformPoints2.C.submoduleAbsDef_18 D μ) polynomial_rings_iff_lem_218 artinGaloisDef_1418 matrixLinearDef_1116 val_iff_lem_160 (fun O h => (matrix_linear_eq_lem_8260 O (.inr h)).2)
    (fun a g => ⟨fun h => ((hU a _).1 (Submodule.subset_span ⟨a, le_rfl, g, h, rfl⟩)).1, fun h => (artin_galois_le_lem_16 un _).elim fun n w => poly_tot_deg_mem_of_mvpoly_lem (polynomial_rings_eq_lem_72 polynomial_rings_iff_lem_218 artinGaloisDef_1418) ((hU n _).2 ⟨h, w⟩)⟩)
    (fun w h g a => (core_arithmetic_mem_lem_832 k K M σ z D y E polynomial_rings_iff_lem_218 submoduleDef_184 artinGaloisDef_1418 w h).1 g ((rr w).2.2.1 m0 g a)) (core_arithmetic_eq_lem_4516 k M artinGaloisDef_1418.fg _) al
  exact ⟨m, l, (rr m).2.2.2 p q r⟩
end UniformPoints2.MatrixLinearNs1628.C
