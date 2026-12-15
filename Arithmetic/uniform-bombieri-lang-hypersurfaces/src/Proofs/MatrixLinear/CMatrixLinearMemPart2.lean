import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.MatrixLinear.CSubmoduleAbsExists
import Proofs.PolynomialRings.CPolynomialRingsEqPart10
set_option autoImplicit false

namespace UniformPoints2.MatrixLinearNs2406.C
open UniformPoints2.C

theorem matrix_linear_mem_lem_1030 (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ]
    [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : UniformBounds.ArtinGaloisNs1316 z D) (μ : ValuationSubring K → ℕ) (a b : ℕ) :
    submoduleAbsDef_18 D μ a * submoduleAbsDef_18 D μ b ≤ submoduleAbsDef_18 D μ (a + b) :=
  have r := fun m => ((matrix_linear_iff_lem_1256 k K f.fg σ z D f).1 μ m).1
  Submodule.mul_le.2 fun _ p _ q => (r _ _).2 (by simpa only [mul_one] using polynomial_rings_eq_lem_1854 matrix_linear_eq_lem_10120 f ((r _ _).1 p) ((r _ _).1 q))

theorem combinatorics_graph_le_lem_16 (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) (matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) : UniformPoints2.C.IsConvexMeasureExistsPred56 := by
  rintro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top f' μ l artin_galois_mem_lem_526 ⟨convexMeasureDef_642, u, g, tb, n, hg⟩
  have r := (matrix_linear_iff_lem_1256 k K f.fg σ z D f).1 μ
  have h := low fun a m => ((r l).1 _).1 (hg a m)
  obtain ⟨c, c0, hc⟩ := matrix_linear_mem_lem_8 matrix_linear_eq_lem_10120 f matrixLinearDef_1116 val_exists_lem_172 tb n h
  obtain ⟨S, hS⟩ := f.fg
  obtain ⟨d, d0, L, hd⟩ := den matrix_linear_eq_lem_10120 f core_arithmetic_eq_of_matrix_lem_476 tb n h (Subtype.val : S → K)
  exact ⟨fun c c' => ⟨artin_galois_prop_of_abs_lem (fun a => (r a).2.1 artin_galois_mem_lem_526) c, matrix_linear_le_lem_562 (matrix_linear_mem_lem_1030 matrix_linear_iff_lem_1256 matrix_linear_eq_lem_10120 f μ) c c'⟩, convex_measure_eq_lem_7024 (matrix_linear_mem_lem_1030 matrix_linear_iff_lem_1256 matrix_linear_eq_lem_10120 f μ) (((r 0).1 _).2 matrixLinearDef_936)
    (fun a => (r a).2.1 artin_galois_mem_lem_526) (mvpoly_poly_eq_lem_4 f.tb f'.tb.1) top convexMeasureDef_642 tb.1 n c0 d0 hg (((r _).1 _).2 hc) hS fun a m =>
      ((r _).1 _).2 (hd a (m.imp_right fun q => ⟨⟨a, q⟩, rfl⟩))⟩

end UniformPoints2.MatrixLinearNs2406.C
