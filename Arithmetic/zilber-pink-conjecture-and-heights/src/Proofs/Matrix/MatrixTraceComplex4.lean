import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTrace2
import Proofs.Matrix.MatrixSubmoduleLinearMapEq15
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475

theorem eventually_nhds_of_matrix_lem {m n : Type} [Fintype m] [Fintype n] {f : ℂ → Matrix m n ℝ} {u : ℂ} (h : matrixDef_329 ℝ f {u}) :
    ∀ᶠ z in 𝓝 u, matrixDef_329 ℝ f {z} := by
  have : ∀ᶠ z in 𝓝 u, ∀ i j, AnalyticAt ℝ (fun x => f x i j) z :=
    eventually_all.2 fun i => eventually_all.2 fun j => (h i j u rfl).eventually_analyticAt
  filter_upwards [this] with z hz i j x hx
  exact hx ▸ hz i j

theorem eq_of_matrix_complex_lem_24 {m n : Type} {f f' : ℂ → Matrix m n ℝ} {u : ℂ} (h : matrixDef_329 ℝ f {u}) (h' : matrixDef_329 ℝ f' {u}) :
    matrixDef_329 ℝ (fun z => f z + f' z) {u} ∧ ∀ w, aux_sym_1133 ℝ (fun z => f z + f' z) u w = aux_sym_1133 ℝ f u w + aux_sym_1133 ℝ f' u w := by
  refine ⟨fun i j => (h i j).add (h' i j), fun w => ?_⟩
  ext i j
  simp only [aux_sym_1133, of_apply, Matrix.add_apply]
  rw [fderiv_fun_add (h i j u rfl).differentiableAt (h' i j u rfl).differentiableAt]
  rfl

theorem trace_analytic_eq_of_matrix_lem (u1 : aux_sym_4540) {p r : Type} [Fintype p] [Fintype r] {a b : ℂ → Matrix p r ℝ} {u : ℂ} (ha : matrixDef_329 ℝ a {u})
    (hb : matrixDef_329 ℝ b {u}) : AnalyticAt ℝ (fun z => ((a z)ᵀ * b z).trace) u ∧ ∀ w,
      fderiv ℝ (fun z => ((a z)ᵀ * b z).trace) u w = ((aux_sym_1133 ℝ a u w)ᵀ * b u).trace + ((a u)ᵀ * aux_sym_1133 ℝ b u w).trace := by
  obtain ⟨h1, h2⟩ := (u1 ℝ ℂ {u}).1 _ _ _ (fun z => (a z)ᵀ) b (fun i j => ha j i) hb
  refine ⟨of_matrix_linear_map_lem_11 (traceLinearMap r ℝ ℝ) fun i j => h1 i j u rfl, fun w => ?_⟩
  refine (deriv_eq_of_matrix_linear_map_lem (traceLinearMap r ℝ ℝ) (fun i j => (h1 i j u rfl).differentiableAt) w).trans ?_
  rw [h2 u rfl, map_add]
  rfl

theorem eq_zero_of_matrix_complex_lem_15 (u1 : aux_sym_4540) {m n : Type} {f : ℂ → Matrix m n ℝ} {u : ℂ} (h : matrixDef_329 ℝ f {u}) :
    aux_sym_1133 ℝ (fun z => aux_sym_1133 ℝ f z (I * 1)) u 1 + aux_sym_1133 ℝ (fun z => aux_sym_1133 ℝ f z (I * I)) u I = 0 := by
  have h1 := fun v v' => ((u1 ℝ ℂ {u}).2.1 _ _ f h v).2 u rfl v'
  rw [h1 (I * I), mul_one, I_mul_I]
  ext i j
  simp [aux_sym_1133]

theorem deriv_of_complex_analytic_lem_4 {ψ : ℂ → ℝ} {u : ℂ} (hψ : AnalyticAt ℝ ψ u) (h0 : 0 ≤ ψ u) (w : ℂ) :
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

theorem trace_eq_of_matrix_lem_12 {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : Mᵀ = M) (a b : Matrix p r ℝ) :
    (aᵀ * (M * b)).trace = (bᵀ * (M * a)).trace := by
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]

theorem trace_eq_zero_of_matrix_lem_3 {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : M.PosDef) (a : Matrix p r ℝ) :
    0 ≤ (aᵀ * (M * a)).trace ∧ ((aᵀ * (M * a)).trace = 0 → a = 0) := by
  have h1 : ∀ j, 0 ≤ (aᵀ * (M * a)) j j := fun j => h.posSemidef.dotProduct_mulVec_nonneg (aᵀ j)
  refine ⟨Finset.sum_nonneg fun j _ => h1 j, fun h0 => ?_⟩
  ext i j
  by_contra aux_sym_8036
  exact (h.dotProduct_mulVec_pos (x := aᵀ j) fun e => aux_sym_8036 (congrFun e i)).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => h1 j).1 h0 j (Finset.mem_univ j))

theorem trace_le_of_matrix_lem_2 {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : M.PosDef) (a b : Matrix p r ℝ) :
    (aᵀ * (M * b)).trace ^ 2 ≤ (aᵀ * (M * a)).trace * (bᵀ * (M * b)).trace := by
  have := discrim_le_zero (a := (bᵀ * (M * b)).trace) (b := 2 * (aᵀ * (M * b)).trace) (c := (aᵀ * (M * a)).trace)
    fun t => by
      have h1 := (trace_eq_zero_of_matrix_lem_3 h (a + t • b)).1
      simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        trace_add, trace_smul, smul_eq_mul, trace_eq_of_matrix_lem_12 (M := M) h.1.eq b a] at h1
      linarith
  rw [discrim] at this
  linarith

theorem aux_lem_21195 : auxDef_7925 := by
  intro u1 p r _ _ _ H K y q u0 hH hK hy hq aux_sym_398
  simp only [Matrix.mul_assoc]
  set ψ : ℂ → ℝ := fun u => ((y u)ᵀ * (H u * y u)).trace with hψ
  have mul := fun u => (u1 ℝ ℂ {u}).1
  obtain ⟨hP, hD⟩ := aux_sym_398.self_of_nhds
  have d1 : ∀ w, ∀ᶠ u in 𝓝 u0, fderiv ℝ ψ u w =
      ((y u)ᵀ * (aux_sym_1133 ℝ q u (I * w) + aux_sym_1133 ℝ q u (I * w) + H u * (aux_sym_1133 ℝ K u (I * w) * y u))).trace := fun w => by
    filter_upwards [aux_sym_398, eventually_nhds_of_matrix_lem hH, eventually_nhds_of_matrix_lem hy] with u h1 h2 h3
    obtain ⟨h4, h5⟩ := mul u _ _ _ H y h2 h3
    rw [(trace_analytic_eq_of_matrix_lem u1 h3 h4).2, h5 u rfl, trace_eq_of_matrix_lem_12 (M := H u) h1.1.1.eq, (h1.2 w).1, (h1.2 w).2]
    simp only [Matrix.mul_add, trace_add, Matrix.mul_assoc]
    ring
  have hsym : ∀ w, (H u0 * aux_sym_1133 ℝ K u0 (I * w))ᵀ = H u0 * aux_sym_1133 ℝ K u0 (I * w) := fun w => by
    rw [← (hD w).1]
    exact eq_of_nhds_lem_7 (f := fun z => (H z)ᵀ) (aux_sym_398.mono fun z hz => hz.1.1.eq) w
  have d2 : ∀ w, ∃ n : ℝ, ((aux_sym_1133 ℝ y u0 w)ᵀ * (H u0 * aux_sym_1133 ℝ y u0 w)).trace ≤ n ∧ fderiv ℝ ψ u0 w ^ 2 ≤ 2 * ψ u0 * n ∧
      fderiv ℝ (fun z => fderiv ℝ ψ z w) u0 w = n + 2 * ((y u0)ᵀ * aux_sym_1133 ℝ (fun z => aux_sym_1133 ℝ q z (I * w)) u0 w).trace +
        ((y u0)ᵀ * (H u0 * (aux_sym_1133 ℝ (fun z => aux_sym_1133 ℝ K z (I * w)) u0 w * y u0))).trace := fun w => by
    have a1 := ((u1 ℝ ℂ {u0}).2.1 _ _ q hq (I * w)).1
    obtain ⟨a2, a3⟩ := mul u0 _ _ _ _ y ((u1 ℝ ℂ {u0}).2.1 _ _ K hK (I * w)).1 hy
    obtain ⟨aux_sym_6438, aux_sym_6135⟩ := mul u0 _ _ _ H _ hH a2
    obtain ⟨aux_sym_1912, a7⟩ := eq_of_matrix_complex_lem_24 a1 a1
    obtain ⟨aux_sym_10581, aux_sym_6807⟩ := eq_of_matrix_complex_lem_24 aux_sym_1912 aux_sym_6438
    rw [Filter.EventuallyEq.fderiv_eq (d1 w), (trace_analytic_eq_of_matrix_lem u1 hy aux_sym_10581).2, aux_sym_6807, a7, aux_sym_6135 u0 rfl, a3 u0 rfl, (d1 w).self_of_nhds,
      (hD w).1, ← (hD w).2]
    have s1 := trace_eq_of_matrix_lem_12 (r := r) (hsym w) (y u0)
    simp only [Matrix.mul_assoc] at s1
    generalize aux_sym_1133 ℝ K u0 (I * w) = A, aux_sym_1133 ℝ y u0 w = x at *
    have c1 := trace_le_of_matrix_lem_2 hP (y u0) x
    have c2 := trace_le_of_matrix_lem_2 hP (y u0) (x + A * y u0)
    refine ⟨(xᵀ * (H u0 * x)).trace + ((x + A * y u0)ᵀ * (H u0 * (x + A * y u0))).trace,
      le_add_of_nonneg_right (trace_eq_zero_of_matrix_lem_3 hP _).1, ?_, ?_⟩
    · rw [add_assoc, ← Matrix.mul_add (H u0), Matrix.mul_add (y u0)ᵀ, trace_add]
      nlinarith [sq_nonneg (((y u0)ᵀ * (H u0 * x)).trace - ((y u0)ᵀ * (H u0 * (x + A * y u0))).trace)]
    · have s2 := trace_eq_of_matrix_lem_12 (M := H u0) hP.1.eq (A * y u0) x
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_assoc]
      linarith [s1 x, s1 (A * y u0)]
  obtain ⟨n1, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := d2 1
  obtain ⟨aux_sym_6544, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := d2 I
  have e1 := congrArg (fun Z => ((y u0)ᵀ * Z).trace) (eq_zero_of_matrix_complex_lem_15 u1 hq)
  have e2 := congrArg (fun Z => ((y u0)ᵀ * (H u0 * (Z * y u0))).trace) (eq_zero_of_matrix_complex_lem_15 u1 hK)
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_zero, Matrix.zero_mul, trace_zero] at e1 e2
  have p0 : 0 ≤ ψ u0 := (trace_eq_zero_of_matrix_lem_3 hP _).1
  have aux_sym_5420 : AnalyticAt ℝ ψ u0 := (trace_analytic_eq_of_matrix_lem u1 hy (mul u0 _ _ _ H y hH hy).1).1
  have p1 := trace_eq_zero_of_matrix_lem_3 hP (aux_sym_1133 ℝ y u0 1)
  have p2 := (trace_eq_zero_of_matrix_lem_3 hP (aux_sym_1133 ℝ y u0 I)).1
  have hs : 0 < 4 * √(1 + ψ u0) ^ 3 := by positivity
  have key : 2 * (n1 + aux_sym_6544) ≤ aux_sym_2369 (fun u => √(1 + ψ u)) u0 * (4 * √(1 + ψ u0) ^ 3) := by
    have aux_sym_7858 : fderiv ℝ (fun z => fderiv ℝ ψ z I) u0 I = n1 + aux_sym_6544 - fderiv ℝ (fun z => fderiv ℝ ψ z 1) u0 1 := by
      linarith
    rw [aux_sym_2369, deriv_of_complex_analytic_lem_4 aux_sym_5420 p0, deriv_of_complex_analytic_lem_4 aux_sym_5420 p0, ← add_div, div_mul_cancel₀ _ hs.ne', aux_sym_7858]
    linarith
  refine ⟨nonneg_of_mul_nonneg_left (le_trans (by linarith [p1.1]) key) hs, fun h0 => p1.2 ?_⟩
  rw [h0, zero_mul] at key
  linarith [p1.1]

end aux_sym_2832.aux_sym_5475
