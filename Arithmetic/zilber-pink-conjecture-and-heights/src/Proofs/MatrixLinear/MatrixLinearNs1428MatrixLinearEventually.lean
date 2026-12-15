import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428Lift
import Proofs.MatrixLinear.MatrixLinearNs1428SumEqMatrix
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428

theorem matrix_linear_eventually_of_matrix_lem {m n : Type} [Fintype m] [Fintype n] {f : ℂ → Matrix m n ℝ} {u : ℂ} (h : IsAnalyticMatrixMatrixEqPred ℝ f {u}) :
    ∀ᶠ z in 𝓝 u, IsAnalyticMatrixMatrixEqPred ℝ f {z} := by
  have : ∀ᶠ z in 𝓝 u, ∀ i j, AnalyticAt ℝ (fun x => f x i j) z :=
    eventually_all.2 fun i => eventually_all.2 fun j => (h i j u rfl).eventually_analyticAt
  filter_upwards [this] with z hz i j x hx
  exact hx ▸ hz i j

theorem matrix_linear_eq_of_matrix_lem_154 {m n : Type} {f f' : ℂ → Matrix m n ℝ} {u : ℂ} (h : IsAnalyticMatrixMatrixEqPred ℝ f {u}) (h' : IsAnalyticMatrixMatrixEqPred ℝ f' {u}) :
    IsAnalyticMatrixMatrixEqPred ℝ (fun z => f z + f' z) {u} ∧ ∀ w, convexMeasureDef_96 ℝ (fun z => f z + f' z) u w = convexMeasureDef_96 ℝ f u w + convexMeasureDef_96 ℝ f' u w := by
  refine ⟨fun i j => (h i j).add (h' i j), fun w => ?_⟩
  ext i j
  simp only [convexMeasureDef_96, of_apply, Matrix.add_apply]
  rw [fderiv_fun_add (h i j u rfl).differentiableAt (h' i j u rfl).differentiableAt]
  rfl

theorem deriv_eq_of_matrix_lem_2 (u1 : PolynomialRingsNs994) {p r : Type} [Fintype p] [Fintype r] {a b : ℂ → Matrix p r ℝ} {u : ℂ} (ha : IsAnalyticMatrixMatrixEqPred ℝ a {u})
    (hb : IsAnalyticMatrixMatrixEqPred ℝ b {u}) : AnalyticAt ℝ (fun z => ((a z)ᵀ * b z).trace) u ∧ ∀ w,
      fderiv ℝ (fun z => ((a z)ᵀ * b z).trace) u w = ((convexMeasureDef_96 ℝ a u w)ᵀ * b u).trace + ((a u)ᵀ * convexMeasureDef_96 ℝ b u w).trace := by
  obtain ⟨h1, h2⟩ := (u1 ℝ ℂ {u}).1 _ _ _ (fun z => (a z)ᵀ) b (fun i j => ha j i) hb
  refine ⟨matrix_linear_eq_of_matrix_lem_1420 (traceLinearMap r ℝ ℝ) fun i j => h1 i j u rfl, fun w => ?_⟩
  refine (deriv_eq_of_diff_matrix_lem (traceLinearMap r ℝ ℝ) (fun i j => (h1 i j u rfl).differentiableAt) w).trans ?_
  rw [h2 u rfl, map_add]
  rfl

theorem matrix_linear_eq_zero_of_matrix_lem_48 (u1 : PolynomialRingsNs994) {m n : Type} {f : ℂ → Matrix m n ℝ} {u : ℂ} (h : IsAnalyticMatrixMatrixEqPred ℝ f {u}) :
    convexMeasureDef_96 ℝ (fun z => convexMeasureDef_96 ℝ f z (I * 1)) u 1 + convexMeasureDef_96 ℝ (fun z => convexMeasureDef_96 ℝ f z (I * I)) u I = 0 := by
  have h1 := fun v v' => ((u1 ℝ ℂ {u}).2.1 _ _ f h v).2 u rfl v'
  rw [h1 (I * I), mul_one, I_mul_I]
  ext i j
  simp [convexMeasureDef_96]

theorem deriv_eq_lem_526 {ψ : ℂ → ℝ} {u : ℂ} (hψ : AnalyticAt ℝ ψ u) (h0 : 0 ≤ ψ u) (w : ℂ) :
    fderiv ℝ (fun z => fderiv ℝ (fun x => √(1 + ψ x)) z w) u w =
      (2 * (1 + ψ u) * fderiv ℝ (fun z => fderiv ℝ ψ z w) u w - fderiv ℝ ψ u w ^ 2) / (4 * √(1 + ψ u) ^ 3) := by
  have h1 : 0 < 1 + ψ u := by linarith
  have h2 : (fun z => fderiv ℝ (fun x => √(1 + ψ x)) z w) =ᶠ[𝓝 u] fun z => (2 * √(1 + ψ z))⁻¹ * fderiv ℝ ψ z w := by
    filter_upwards [hψ.eventually_analyticAt,
      (continuousAt_const.add hψ.continuousAt).eventually (lt_mem_nhds h1)] with z hz hz'
    rw [((hz.differentiableAt.hasFDerivAt.const_add 1).sqrt (ne_of_gt hz')).fderiv]
    simp
  have hs := Real.sqrt_pos.2 h1
  have h3 := (((Real.hasDerivAt_sqrt h1.ne').const_mul 2).fun_inv (by positivity)).comp_hasFDerivAt
    (f := fun z => 1 + ψ z) u (hψ.differentiableAt.hasFDerivAt.const_add 1)
  have h4 : DifferentiableAt ℝ (fun z => fderiv ℝ ψ z w) u :=
    hψ.fderiv.differentiableAt.clm_apply (differentiableAt_const w)
  rw [h2.fderiv_eq]
  refine (congrArg (fun L => L w) (h3.fun_mul h4.hasFDerivAt).fderiv).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp]
  have h5 := Real.sq_sqrt h1.le
  generalize √(1 + ψ u) = s at *
  rw [← h5]
  field_simp
  ring

theorem matrix_linear_eq_of_matrix_lem_458 {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : Mᵀ = M) (a b : Matrix p r ℝ) :
    (aᵀ * (M * b)).trace = (bᵀ * (M * a)).trace := by
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]

theorem matrix_linear_eq_zero_of_matrix_lem_80 {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : M.PosDef) (a : Matrix p r ℝ) :
    0 ≤ (aᵀ * (M * a)).trace ∧ ((aᵀ * (M * a)).trace = 0 → a = 0) := by
  have h1 : ∀ j, 0 ≤ (aᵀ * (M * a)) j j := fun j => h.posSemidef.dotProduct_mulVec_nonneg (aᵀ j)
  refine ⟨Finset.sum_nonneg fun j _ => h1 j, fun h0 => ?_⟩
  ext i j
  by_contra coeff_ne_zero_of_val_lem
  exact (h.dotProduct_mulVec_pos (x := aᵀ j) fun e => coeff_ne_zero_of_val_lem (congrFun e i)).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => h1 j).1 h0 j (Finset.mem_univ j))

theorem matrix_linear_le_of_matrix_lem_86 {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : M.PosDef) (a b : Matrix p r ℝ) :
    (aᵀ * (M * b)).trace ^ 2 ≤ (aᵀ * (M * a)).trace * (bᵀ * (M * b)).trace := by
  have := discrim_le_zero (a := (bᵀ * (M * b)).trace) (b := 2 * (aᵀ * (M * b)).trace) (c := (aᵀ * (M * a)).trace)
    fun t => by
      have h1 := (matrix_linear_eq_zero_of_matrix_lem_80 h (a + t • b)).1
      simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        trace_add, trace_smul, smul_eq_mul, matrix_linear_eq_of_matrix_lem_458 (M := M) h.1.eq b a] at h1
      linarith
  rw [discrim] at this
  linarith

theorem matrix_eq_lem_1956 : IsComplexAnalyticEqPred198 := by
  intro u1 p r _ _ _ H K y q u0 hH hK hy hq matrix_linear_eq_of_mvpoly_poly_lem_12
  simp only [Matrix.mul_assoc]
  set ψ : ℂ → ℝ := fun u => ((y u)ᵀ * (H u * y u)).trace with hψ
  have mul := fun u => (u1 ℝ ℂ {u}).1
  obtain ⟨hP, hD⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds
  have d1 : ∀ w, ∀ᶠ u in 𝓝 u0, fderiv ℝ ψ u w =
      ((y u)ᵀ * (convexMeasureDef_96 ℝ q u (I * w) + convexMeasureDef_96 ℝ q u (I * w) + H u * (convexMeasureDef_96 ℝ K u (I * w) * y u))).trace := fun w => by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eventually_of_matrix_lem hH, matrix_linear_eventually_of_matrix_lem hy] with u h1 h2 h3
    obtain ⟨h4, h5⟩ := mul u _ _ _ H y h2 h3
    rw [(deriv_eq_of_matrix_lem_2 u1 h3 h4).2, h5 u rfl, matrix_linear_eq_of_matrix_lem_458 (M := H u) h1.1.1.eq, (h1.2 w).1, (h1.2 w).2]
    simp only [Matrix.mul_add, trace_add, Matrix.mul_assoc]
    ring
  have hsym : ∀ w, (H u0 * convexMeasureDef_96 ℝ K u0 (I * w))ᵀ = H u0 * convexMeasureDef_96 ℝ K u0 (I * w) := fun w => by
    rw [← (hD w).1]
    exact complex_analytic_eq_of_matrix_lem_34 (f := fun z => (H z)ᵀ) (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun z hz => hz.1.1.eq) w
  have d2 : ∀ w, ∃ n : ℝ, ((convexMeasureDef_96 ℝ y u0 w)ᵀ * (H u0 * convexMeasureDef_96 ℝ y u0 w)).trace ≤ n ∧ fderiv ℝ ψ u0 w ^ 2 ≤ 2 * ψ u0 * n ∧
      fderiv ℝ (fun z => fderiv ℝ ψ z w) u0 w = n + 2 * ((y u0)ᵀ * convexMeasureDef_96 ℝ (fun z => convexMeasureDef_96 ℝ q z (I * w)) u0 w).trace +
        ((y u0)ᵀ * (H u0 * (convexMeasureDef_96 ℝ (fun z => convexMeasureDef_96 ℝ K z (I * w)) u0 w * y u0))).trace := fun w => by
    have a1 := ((u1 ℝ ℂ {u0}).2.1 _ _ q hq (I * w)).1
    obtain ⟨a2, a3⟩ := mul u0 _ _ _ _ y ((u1 ℝ ℂ {u0}).2.1 _ _ K hK (I * w)).1 hy
    obtain ⟨polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := mul u0 _ _ _ H _ hH a2
    obtain ⟨polynomial_rings_exists_lem_148, a7⟩ := matrix_linear_eq_of_matrix_lem_154 a1 a1
    obtain ⟨core_arithmetic_le_lem_6554, artin_galois_le_lem_2288⟩ := matrix_linear_eq_of_matrix_lem_154 polynomial_rings_exists_lem_148 polynomial_rings_le_lem_1128
    rw [Filter.EventuallyEq.fderiv_eq (d1 w), (deriv_eq_of_matrix_lem_2 u1 hy core_arithmetic_le_lem_6554).2, artin_galois_le_lem_2288, a7, polynomial_rings_le_lem_1056 u0 rfl, a3 u0 rfl, (d1 w).self_of_nhds,
      (hD w).1, ← (hD w).2]
    have s1 := matrix_linear_eq_of_matrix_lem_458 (r := r) (hsym w) (y u0)
    simp only [Matrix.mul_assoc] at s1
    generalize convexMeasureDef_96 ℝ K u0 (I * w) = A, convexMeasureDef_96 ℝ y u0 w = x at *
    have c1 := matrix_linear_le_of_matrix_lem_86 hP (y u0) x
    have c2 := matrix_linear_le_of_matrix_lem_86 hP (y u0) (x + A * y u0)
    refine ⟨(xᵀ * (H u0 * x)).trace + ((x + A * y u0)ᵀ * (H u0 * (x + A * y u0))).trace,
      le_add_of_nonneg_right (matrix_linear_eq_zero_of_matrix_lem_80 hP _).1, ?_, ?_⟩
    · rw [add_assoc, ← Matrix.mul_add (H u0), Matrix.mul_add (y u0)ᵀ, trace_add]
      nlinarith [sq_nonneg (((y u0)ᵀ * (H u0 * x)).trace - ((y u0)ᵀ * (H u0 * (x + A * y u0))).trace)]
    · have s2 := matrix_linear_eq_of_matrix_lem_458 (M := H u0) hP.1.eq (A * y u0) x
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_assoc]
      linarith [s1 x, s1 (A * y u0)]
  obtain ⟨n1, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := d2 1
  obtain ⟨polynomial_rings_not_lem_24, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := d2 I
  have e1 := congrArg (fun Z => ((y u0)ᵀ * Z).trace) (matrix_linear_eq_zero_of_matrix_lem_48 u1 hq)
  have e2 := congrArg (fun Z => ((y u0)ᵀ * (H u0 * (Z * y u0))).trace) (matrix_linear_eq_zero_of_matrix_lem_48 u1 hK)
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_zero, Matrix.zero_mul, trace_zero] at e1 e2
  have p0 : 0 ≤ ψ u0 := (matrix_linear_eq_zero_of_matrix_lem_80 hP _).1
  have matrix_linear_eq_lem_6810 : AnalyticAt ℝ ψ u0 := (deriv_eq_of_matrix_lem_2 u1 hy (mul u0 _ _ _ H y hH hy).1).1
  have p1 := matrix_linear_eq_zero_of_matrix_lem_80 hP (convexMeasureDef_96 ℝ y u0 1)
  have p2 := (matrix_linear_eq_zero_of_matrix_lem_80 hP (convexMeasureDef_96 ℝ y u0 I)).1
  have hs : 0 < 4 * √(1 + ψ u0) ^ 3 := by positivity
  have key : 2 * (n1 + polynomial_rings_not_lem_24) ≤ derivDef_38 (fun u => √(1 + ψ u)) u0 * (4 * √(1 + ψ u0) ^ 3) := by
    have matrix_linear_eq_lem_9940 : fderiv ℝ (fun z => fderiv ℝ ψ z I) u0 I = n1 + polynomial_rings_not_lem_24 - fderiv ℝ (fun z => fderiv ℝ ψ z 1) u0 1 := by
      linarith
    rw [derivDef_38, deriv_eq_lem_526 matrix_linear_eq_lem_6810 p0, deriv_eq_lem_526 matrix_linear_eq_lem_6810 p0, ← add_div, div_mul_cancel₀ _ hs.ne', matrix_linear_eq_lem_9940]
    linarith
  refine ⟨nonneg_of_mul_nonneg_left (le_trans (by linarith [p1.1]) key) hs, fun h0 => p1.2 ?_⟩
  rw [h0, zero_mul] at key
  linarith [p1.1]

end OptimalSubvarieties.MatrixLinearNs1428
