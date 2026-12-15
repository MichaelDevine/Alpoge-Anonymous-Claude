import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.CoreArithmetic.LCoreArithmeticEqPart4
import Proofs.ComplexAnalytic.LComplexAnalyticExists
import Proofs.MatrixLinear.LMatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs2232
open Matrix PureShimura.L
variable {D : PolynomialRingsNs280} {x y z : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {a : IsPolynomialRingsEqPred490 D.n ℚ}
theorem matrix_linear_eq_zero_lem_1582 (d : D.deriv_sum_eq_of_coeff_lem U = U) : ∀ a ∈ matrixLinearDef_666 U, ∀ z ∈ matrixLinearDef_666 (D.cen U), matrixLinearDef_2 D a z = 0 := fun a m z c => by
  refine (toBilin'_apply' _ _ _).symm.trans ((submodule_iff_lem_198 (W := LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℝ) a))).2 (fun w k =>
    (toBilin'_apply' _ _ _).trans ((matrix_linear_eq_lem_2948 _ _).trans (complex_analytic_eq_zero_lem_58 (fun x hx => ?_) a m))) c)
  have : D.deriv_sum_eq_of_coeff_lem U ≤ LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℚ) w) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, u', -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [← neg_eq_zero, ← matrix_eq_lem_1636, matrix_linear_iff_lem_1120.1 k u hu, zero_dotProduct])
  exact (toBilin'_apply' _ _ _).symm.trans (this (d.ge hx))
theorem matrix_linear_mem_lem_2624 (a : IsPolynomialRingsEqPred490 D.n ℚ) : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun x m x' m' => by
  rw [LinearMap.mem_ker, mulVecLin_apply] at m m' ⊢
  rw [matrix_linear_eq_lem_128, m, m', sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]
theorem matrix_linear_eq_zero_lem_1286 (h : CoreArithmeticNs3214 D y a) : y ∈ matrixLinearDef_666 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := matrix_linear_iff_lem_1258.2 fun φ => by
  rw [LinearMap.mem_ker, mulVecLin_apply, matrix_eq_lem_1910, ← submodule_mem_lem_92, show ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0 from h, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem matrix_linear_eq_zero_lem_1128 (h : U ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin) : a ∈ D.cen U := matrix_linear_iff_lem_1120.2 fun x m => by
  rw [matrix_eq_lem_1910, show ad D.L ℚ a *ᵥ x = 0 from h m, neg_zero]
theorem matrix_linear_eq_zero_lem_1284 (h : y ∈ D.X) (e : ad D.L ℝ y *ᵥ z = 0) (p : 0 ≤ matrixLinearDef_2 D z z) : z = 0 := by_contra fun d => by
  have := matrix_linear_lt_lem_212 h d
  rw [e, mulVec_zero, smul_zero, add_zero] at this
  exact this.not_ge p
theorem matrix_linear_eq_zero_lem_92 (h : matrix_linear_prop_of_prime_lem_26 a = 0) : a = 0 := funext fun i => Rat.cast_eq_zero.1 (congrFun h i)
theorem matrix_linear_eq_lem_426 (h : y ∈ D.X) : D.ArtinGaloisNs1668 ⊤ y := ⟨h, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩
theorem prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266 := fun D => by
  have core_arithmetic_le_lem_6338 := complex_analytic_eq_lem_476 matrix_linear_eq_lem_10916 submodule_eq_lem_448 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478
  have val_fld_3346 := matrix_linear_exists_lem_1212 matrix_linear_eq_lem_10916 submodule_eq_lem_448 core_arithmetic_le_lem_6338 (matrix_linear_le_lem_2076 matrix_linear_eq_lem_10916 submodule_eq_lem_448 core_arithmetic_eq_lem_4782)
  refine ⟨?_, fun y h => ⟨fun a => ⟨fun k => matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 k) y (matrix_linear_eq_lem_13516 h).2.2, fun k =>
    matrix_linear_eq_zero_lem_1128 (sInf_le ⟨matrix_linear_mem_lem_2624 a, matrix_linear_eq_zero_lem_1286 k⟩)⟩, fun _ => matrix_linear_eq_zero_lem_1284 h, fun _ => matrix_linear_eq_zero_lem_1582⟩⟩
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨U, -, t0, polynomial_rings_lt_lem_158⟩ := (val_fld_3346 D ⊤ D.y₀).1 (matrix_linear_eq_lem_426 sumDef_200)
  have w : ∀ y ∈ D.X, y ∈ D.submoduleAbsDef U D.y₀ := fun y m => polynomial_rings_lt_lem_158 ▸ ⟨m, matrix_linear_mem_lem_2534⟩
  obtain ⟨tt, matrix_linear_eq_lem_1834, -⟩ := (val_fld_3346 D U _).2 t0
  have norm_sum_eq_lem_28 : ∀ y V, D.ArtinGaloisNs1668 V y → (∀ x ∈ D.X, x - y ∈ matrixLinearDef_666 V) → D.pp y ≤ matrixLinearDef_666 V := fun y V v k b p => by
    obtain ⟨x, -, a, e⟩ := matrix_linear_iff_lem_650 matrix_linear_eq_lem_10916 submodule_eq_lem_448 core_arithmetic_eq_lem_4782 v.1 Filter.univ_mem p
    exact (e _ (matrix_linear_iff_lem_510 v.2.1) (matrix_linear_mem_of_submodule_lem_232 v.2.2)).1 (k x a)
  have coreArithmeticDef_2424 : ∀ y ∈ D.X, ∀ v, ad D.L ℝ y *ᵥ v ∈ matrixLinearDef_666 U := fun y m v => norm_sum_eq_lem_28 y U (tt y (w y m)).1 (fun x a => by
    simpa using sub_mem (w x a).2 (w y m).2) ⟨v, rfl⟩
  have polynomial_rings_eq_lem_2682 : ∀ y ∈ D.X, y ∈ matrixLinearDef_666 U := fun y m => by
    obtain ⟨a, ha, c⟩ := (core_arithmetic_le_lem_6338 D U y (tt y (w y m)).1).2.2.1
    have z : ad D.L ℝ (y - a) * ad D.L ℝ y = 0 := mvpoly_poly_coeff_eq_lem_76 fun u v => by
      rw [← mulVec_mulVec, matrix_eq_lem_1910, matrix_linear_iff_lem_1038.1 c _ (coreArithmeticDef_2424 y m v), neg_zero, zero_mulVec]
    have e := matrix_linear_eq_zero_lem_986 (L := D.L) (y - a)
    rw [matrix_linear_eq_lem_7996, sub_mulVec, matrix_linear_iff_lem_1038.1 c a ha, sub_zero] at e
    rwa [sub_eq_zero.1 (matrix_linear_eq_zero_lem_1284 m e (by
      rw [matrixLinearDef_2, sub_dotProduct, show a ⬝ᵥ _ = 0 from matrix_linear_eq_zero_lem_1582 matrix_linear_eq_lem_1834 a ha _ c, matrix_linear_eq_lem_2948, matrix_linear_eq_lem_12614, z, trace_zero, sub_zero]))]
  have h_le_hyp_6934 : ∀ a, a ∈ D.cen U ↔ ∀ x ∈ D.X, CoreArithmeticNs3214 D x a := fun a => ⟨fun k x m => matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 k) x (polynomial_rings_eq_lem_2682 x m), fun k =>
    matrix_linear_eq_zero_lem_1128 (t0.2 _ (matrix_linear_mem_lem_2624 a) (inf_le_right.trans (norm_sum_eq_lem_28 _ _ (abelian_heights_eq_lem_404 ⟨sumDef_200, matrix_linear_mem_lem_2624 a, matrix_linear_eq_zero_lem_1286 (k _ sumDef_200)⟩) fun x b =>
      sub_mem (matrix_linear_eq_zero_lem_1286 (k x b)) (matrix_linear_eq_zero_lem_1286 (k _ sumDef_200)))))⟩
  refine ⟨U, ⟨Submodule.disjoint_def.2 fun a m k => matrix_linear_eq_zero_lem_92 (complex_analytic_eq_zero_lem_56 t0.1 _ (submodule_iff_lem_144 m) fun x b =>
    (matrix_linear_eq_lem_2948 _ _).trans (matrix_linear_eq_zero_lem_1582 matrix_linear_eq_lem_1834 x b _ (submodule_iff_lem_144 k))), codisjoint_iff_le_sup.2 fun z _ => ?_⟩, h_le_hyp_6934, fun y m =>
      ⟨tt y (w y m), polynomial_rings_eq_lem_2682 y m, fun V v => ((val_fld_3346 D V y).2 v).2.2 U _ t0.1 fun x a => w x a.1⟩⟩
  obtain ⟨b, m, k⟩ := complex_analytic_exists_of_submodule_lem (L := D.L) U (fun w a k => matrix_linear_eq_zero_lem_92 (complex_analytic_eq_zero_lem_56 t0.1 _ (submodule_iff_lem_144 a) (complex_analytic_eq_zero_lem_58 k))) z
  refine Submodule.mem_sup.2 ⟨b, m, z - b, (h_le_hyp_6934 _).2 fun x a => complex_analytic_eq_zero_lem_56 (matrix_linear_eq_lem_426 a) _ matrix_linear_mem_lem_2534 fun v _ => ?_, add_sub_cancel _ _⟩
  rw [matrix_eq_lem_1636, complex_analytic_eq_zero_lem_58 k _ (coreArithmeticDef_2424 x a v), neg_zero]

end PureShimura.MatrixLinearNs806.MatrixLinearNs2232
