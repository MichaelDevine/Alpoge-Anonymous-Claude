module

public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasureEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs2708CoreArithmeticEq
public import Proofs.MatrixLinear.MatrixLinearNs2708ConvexMeasure372Part2

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2708
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)
  {a b : ℕ} (h : a ≠ b)

abbrev zmodDef_206 (a b : ℕ) : ConvexMeasureCellNs8 Ω := X.core_arithmetic_le_lem_114 (convexMeasureDef_372 a b)
abbrev MatrixLinearNs1182 (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (absDef_232 0 a b s)
abbrev matrixLinearDef (a b : ℕ) (s : OnePoint (AlgClosureLoc6 p)) : Ω.F := IsConvexMeasureEqZeroPred22 (X.matrixLinearDef_216 a) (MatrixLinearNs1182 X a b 1) s
abbrev coreArithmeticDef_20 (a b : ℕ) (s : OnePoint (AlgClosureLoc6 p)) : Ω.F :=
  coreArithmeticDef_844 (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 a))) (MatrixLinearNs1182 X a b 1) (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 b))) s

omit [Fact p.Prime] in
theorem submodule_eq_zero_lem_52 (v : IsSubmoduleIffPred42 p m) : MatrixLinearNs1468 (coreArithmeticDef_62 v) := .inl (Submodule.fg_span_singleton v)
theorem matrix_linear_eq_zero_lem_1416 (a : ℕ) (c : ℝ) : (X.matrixLinearDef_216 a).up.schemes_curves_eq_lem_2 {c} = 0 := by
  rw [X.matrix_linear_eq_lem_11110, X.abs_eq_lem_1526 (a := a) (by simp), X.matrix_linear_eq_zero_lem_912]
include h
theorem zmod_eq_lem_656 : (zmodDef_206 X a b).up = X.ζ (.span _ {convexMeasureDef_40 a, convexMeasureDef_40 b}) :=
  (X.matrix_linear_eq_lem_9328 _ (matrix_linear_ne_lem_86 h)).1.trans (congrArg X.ζ (abs_eq_lem_704 h))
theorem matrix_linear_eq_of_zmod_lem_120 (s : ZMod (p ^ (m + 1))) : (zmodDef_206 X a b).WittSubspacePointsNs4 (MatrixLinearNs1182 X a b s) :=
  X.sum_mem_lem_1840 (.inl (matrix_linear_eq_zero_of_zmod_lem_16 0 s)) (matrix_linear_eq_lem_6092 ((matrix_linear_le_of_zmod_lem_14 0 s).trans (abs_eq_lem_704 h).ge))
theorem matrix_linear_eq_lem_13240 (s : OnePoint (AlgClosureLoc6 p)) : (zmodDef_206 X a b).WittSubspacePointsNs4 (matrixLinearDef X a b s) :=
  core_arithmetic_eq_lem_20446 (X.abs_ne_zero_lem_298 _ _).1 (matrix_linear_eq_of_zmod_lem_120 X h 1) (X.abs_ne_zero_lem_298 _ _).2 s
theorem matrix_linear_eq_lem_3206 : (X.matrixLinearDef_216 a).deriv_norm_integral_le_lem_2 ⊞₂ (zmodDef_206 X a b).up = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 b)) := by
  rw [X.matrix_linear_mem_lem_578, zmod_eq_lem_656 X h, X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod _ _ (.inr (submodule_eq_lem_464 1 a)) (.inl (submodule_zmod_le_lem_2 _ _)), submodule_prime_ne_lem_2,
    matrix_linear_le_of_prime_lem h, X.witt_subspace_eq_of_mvpoly_poly_lem_350.top, convex_measure_eq_lem_2438]
theorem matrix_linear_eq_lem_8898 (s : OnePoint (AlgClosureLoc6 p)) : coreArithmeticDef_20 X a b s = matrixLinearDef X a b s ⊞₂ (zmodDef_206 X a b).up := by
  rw [coreArithmeticDef_20, ← matrix_linear_eq_lem_3206 X h, ← X.matrix_linear_eq_lem_11110 a]
  exact core_arithmetic_eq_lem_1908 (X.abs_ne_zero_lem_298 _ _).1 (matrix_linear_eq_of_zmod_lem_120 X h 1) (X.abs_ne_zero_lem_298 _ _).2 s
theorem matrix_linear_eq_lem_5398 : coreArithmeticDef_20 X a b (1 : AlgClosureLoc6 p) = MatrixLinearNs1182 X a b 1 ⊞₂ (zmodDef_206 X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := matrix_linear_ne_zero_lem_24 (p := p) (m := m) h
  rw [convex_measure_eq_lem_5090, zmod_eq_lem_656 X h]
  convert X.witt_subspace_eq_of_mvpoly_poly_lem_350.zmod_fld_6 g 1 using 2 <;> simp [h₀, h₁, matrix_linear_eq_of_zmod_lem_14 h₀ h₁, ZMod.val_one, linear_recurrence_le_lem]
theorem matrix_linear_eq_lem_9832 : matrixLinearDef X a b (1 : AlgClosureLoc6 p) = MatrixLinearNs1182 X a b 1 := by
  have e := congrArg (· ⊞₂ (zmodDef_206 X a b).deriv_norm_integral_le_lem_2) ((matrix_linear_eq_lem_8898 X h _).symm.trans (matrix_linear_eq_lem_5398 X h))
  simpa only [(zmodDef_206 X a b).matrix_linear_eq_lem_3368.convex_measure_eq_lem_4070 (matrix_linear_eq_lem_13240 X h _),
    (zmodDef_206 X a b).matrix_linear_eq_lem_3368.convex_measure_eq_lem_4070 (matrix_linear_eq_of_zmod_lem_120 X h 1)] using e
theorem matrix_linear_eq_lem_8708 (s : AlgClosureLoc6 p) : X.a (matrixLinearDef_1148 p m a b) • coreArithmeticDef_20 X a b s = coreArithmeticDef_20 X a b (1 - s : AlgClosureLoc6 p) := by
  obtain ⟨g, h₀, h₁⟩ := matrix_linear_ne_zero_lem_24 (p := p) (m := m) h
  have e := X.witt_subspace_eq_of_mvpoly_poly_lem_350.base g
  simp only [h₀, h₁, matrix_linear_eq_of_zmod_lem_14 h₀ h₁] at e
  rw [core_arithmetic_eq_lem_3460, MatrixLinearNs1182, X.matrix_linear_eq_lem_3236 _ (submodule_eq_zero_lem_52 _), X.matrix_linear_eq_lem_3236 _ (.inl (matrix_linear_eq_zero_of_zmod_lem_16 0 1)),
    X.matrix_linear_eq_lem_3236 _ (submodule_eq_zero_lem_52 _), submodule_eq_lem_302, submodule_eq_lem_302, matrix_linear_ne_lem_52 h, matrix_linear_ne_lem_8 h, submodule_zmod_eq_lem_30, submodule_ne_lem_6 h,
    ← core_arithmetic_eq_lem_11374, coreArithmeticDef_844, ← convex_measure_eq_lem_6696, ← e, convex_measure_eq_lem_6696]
theorem matrix_linear_eq_lem_12516 (s : AlgClosureLoc6 p) : X.a (matrixLinearDef_1148 p m a b) • matrixLinearDef X a b s = matrixLinearDef X a b (1 - s : AlgClosureLoc6 p) := by
  set g := X.a (matrixLinearDef_1148 p m a b)
  have M := X.sum_mem_lem_1464 (submodule_eq_lem_26 h)
  have up : g • (zmodDef_206 X a b).up = _ := congrArg ConvexMeasureCellNs8.up M
  have k := ConvexMeasureLatticeNs.polynomial_rings_prop_lem_2038 g (matrix_linear_eq_lem_13240 X h s)
  rw [up, show g • (zmodDef_206 X a b).deriv_norm_integral_le_lem_2 = _ from congrArg ConvexMeasureCellNs8.deriv_norm_integral_le_lem_2 M] at k
  have e := congrArg (g • ·) (matrix_linear_eq_lem_8898 X h s)
  rw [matrix_linear_eq_lem_8708 X h, matrix_linear_eq_lem_8898 X h, ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, up] at e
  simpa only [(zmodDef_206 X a b).matrix_linear_eq_lem_3368.convex_measure_eq_lem_4070 k, (zmodDef_206 X a b).matrix_linear_eq_lem_3368.convex_measure_eq_lem_4070 (matrix_linear_eq_lem_13240 X h _)] using
    congrArg (· ⊞₂ (zmodDef_206 X a b).deriv_norm_integral_le_lem_2) e.symm
theorem matrix_linear_eq_lem_7536 (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) : X.a (matrixLinearDef_1148 p m a b) • convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D t)⁻¹ •
    MatrixLinearNs1182 X a b 1 =
    X.a (convexMeasureDef_476 a (convexMeasureDef_40 b)) • convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D t)⁻¹ • MatrixLinearNs1182 X a b (-1) := by
  rw [matrixLinearDef_1148, map_mul, mul_smul, ← map_inv ((X.matrixLinearDef_216 a).tor p D), ← mul_smul (X.a (zmodZmodDef_192 b (-1))),
    X.matrix_linear_eq_lem_6324, mul_smul, MatrixLinearNs1182, X.matrix_linear_eq_lem_3236 _ (.inl (matrix_linear_eq_zero_of_zmod_lem_16 0 1)), matrix_linear_eq_of_zmod_lem_162 h, MatrixLinearNs850.matrixLinearDef_216,
    X.sum_mem_lem_1464 (matrix_linear_eq_lem_4356 _ b _), one_mul, Units.val_neg, Units.val_one]
theorem matrix_linear_prop_lem_912 (D : ℕ) {σ τ : (AlgClosureLoc6 p)ˣ} (e : (σ : AlgClosureLoc6 p) + τ = 1) :
    MatrixLinearExpansionNs (X.a (convexMeasureDef_476 a (convexMeasureDef_40 b)) • convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D σ)⁻¹ • MatrixLinearNs1182 X a b (-1))
      (convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D τ)⁻¹ • MatrixLinearNs1182 X a b 1) (6 / (p : ℝ) ^ D) := by
  have fr : (1 - (σ : AlgClosureLoc6 p) ^ p ^ D : AlgClosureLoc6 p) = (τ : AlgClosureLoc6 p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have n := convex_measure_prop_lem_1634 (matrix_linear_eq_zero_lem_1416 X a) (matrix_linear_eq_lem_9832 X h) D
  have hs := ((n σ).smul (X.a (matrixLinearDef_1148 p m a b))).symm
  rw [matrix_linear_eq_lem_7536 X h, matrix_linear_eq_lem_12516 X h, fr] at hs
  exact (hs.trans (n τ)).mono (by ring_nf; rfl)
theorem matrix_linear_eq_lem_4850 (D : ℕ) : (X.matrixLinearDef_216 a).WittSubspaceNs26 p D 1 (MatrixLinearNs1182 X a b 1) :=
  convex_measure_prop_of_prime_lem_10 p (convex_measure_eq_lem_1400 (matrix_linear_eq_zero_lem_1416 X a) (matrix_linear_eq_lem_9832 X h)) D
end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2708
