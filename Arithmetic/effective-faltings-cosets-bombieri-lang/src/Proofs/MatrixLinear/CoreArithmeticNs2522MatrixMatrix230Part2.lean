import Proofs.CoreArithmetic.TorusFourierNs22CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNs194Part2
import Proofs.MatrixLinear.CoreArithmeticNs2522DetMatrix

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def matrixMatrixDef_230 (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
private theorem matrix_linear_eq_lem_124 {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem matrix_linear_eq_lem_11012 (i : ν) (a b : MatrixStruct42 ν) :
    wittSubspaceDef_82 (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = wittSubspaceDef_82 a b := by
  simp only [wittSubspaceDef_82, matrix_linear_eq_lem_124, add_dotProduct, dotProduct_add,
    single_dotProduct, dotProduct_single,
    Pi.add_apply, Pi.single_eq_same]
  ring

def matrixLinearDef_1172 (i : ν) : CoreArithmeticNs194 ν where
  map :=
    { toFun a := (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      invFun a := (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, add_comm]
      map_smul' := fun c a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      left_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      right_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h] }
  det_eq_lem_278 := 0
  prop_fld_302 l := ⟨(Function.update l.1 i (-l.2 i), Function.update l.2 i (l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, wittSubspaceDef_170]⟩
  prop_fld_32 l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, wittSubspaceDef_170]⟩
  sym_map := matrix_linear_eq_lem_11012 i

omit [Fintype ν] [DecidableEq ν] in
theorem matrix_linear_lt_lem_98 (h : ComplexAnalyticNs12 W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem matrix_det_ne_zero_lem_84 (h : ComplexAnalyticNs12 W) (i : ν) : W i i ≠ 0 := fun h0 => by
  simpa [h0] using matrix_linear_lt_lem_98 h i

theorem matrix_det_eq_lem_268 (i : ν) (W : Matrix ν ν ℂ) : (matrixMatrixDef_230 i W).det = 1 / W i i := by
  rw [matrixMatrixDef_230, ← cramer_apply, cramer_one]
  simp

theorem matrix_linear_eq_of_matrix_lem_254 (i : ν) (W : Matrix ν ν ℂ) (z : ν → ℂ) (j : ν) :
    (matrixMatrixDef_230 i W *ᵥ z) j = if j = i then z i / W i i else z j - W j i * z i / W i i := by
  have : (matrixMatrixDef_230 i W *ᵥ z) j =
      Function.update ((1 : Matrix ν ν ℂ) j) i ((if j = i then 1 else -W j i) / W i i) ⬝ᵥ z := rfl
  rw [this, matrix_linear_eq_lem_124, add_dotProduct, single_dotProduct]
  have h1 : (1 : Matrix ν ν ℂ) j ⬝ᵥ z = z j := congrFun (one_mulVec z) j
  rw [h1]
  by_cases h : j = i
  · subst h; simp; ring
  · simp [h]; ring

theorem matrix_linear_eq_of_matrix_lem_260 (W : Matrix ν ν ℂ) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    matrixDetAbsDef i W *ᵥ Function.update x i s =
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i
        (((W *ᵥ x) i - s) / W i i) := by
  rw [matrix_linear_eq_lem_124 x, mulVec_add, hx, sub_zero]
  funext j
  by_cases hj : j = i
  · subst hj
    have : (matrixDetAbsDef j W *ᵥ x) j = (W *ᵥ x) j / W j j := by
      simp only [mulVec, dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · simp [hk, hx]
      · simp [matrixDetAbsDef, hk]; ring
    rw [Pi.add_apply, this]
    simp [matrixDetAbsDef]; ring
  · have : (matrixDetAbsDef i W *ᵥ x) j = (W *ᵥ x) j - W j i * (W *ᵥ x) i / W i i := by
      simp only [mulVec, dotProduct, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · simp [hk, hx]
      · simp [matrixDetAbsDef, hk, hj]; ring
    rw [Pi.add_apply, this]
    simp [matrixDetAbsDef, hj]; ring

theorem matrix_linear_eq_lem_8930 (h : ComplexAnalyticNs12 W) (i : ν) (a : MatrixStruct42 ν) :
    matrixDef_640 (matrixDetAbsDef i W) ((matrixLinearDef_1172 i).map a) = matrixMatrixDef_230 i W *ᵥ matrixDef_640 W
      a := by
  have hτ := matrix_det_ne_zero_lem_84 h i
  have hx : Function.update (matrixDef_856 a.1) i 0 i = 0 := Function.update_self ..
  have e1 : matrixDef_856 ((matrixLinearDef_1172 i).map a).1 = Function.update
    (Function.update (matrixDef_856 a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, matrixDef_856, matrixLinearDef_1172]
  have e2 : matrixDef_856 ((matrixLinearDef_1172 i).map a).2 = Function.update (matrixDef_856 a.2) i
    (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, matrixDef_856, matrixLinearDef_1172]
  have matrix_linear_eq_lem_9940 (j : ν) :
    (W *ᵥ Function.update (matrixDef_856 a.1) i 0) j = (W *ᵥ matrixDef_856 a.1) j - W j i * a.1
    i := by
    rw [matrix_linear_eq_lem_124, mulVec_add]
    simp [matrixDef_856]; ring
  funext j
  rw [matrix_linear_eq_of_matrix_lem_254, matrixDef_640, e1, e2, matrix_linear_eq_of_matrix_lem_260 W hx]
  by_cases hj : j = i
  · subst hj
    simp only [matrixDef_640, Pi.add_apply, Function.update_self, matrix_linear_eq_lem_9940, ite_true, matrixDef_856]
    field_simp; ring
  · simp only [matrixDef_640, Pi.add_apply, Function.update_of_ne hj, matrix_linear_eq_lem_9940, hj, ite_false,
      matrixDef_856]
    field_simp; ring

omit [Fintype ν] in
private theorem matrix_linear_eq_zero_lem_988 (h : W.IsSymm) (i : ν) : (matrixDetAbsDef i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk :
    k = i <;> simp [matrixDetAbsDef, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem matrix_linear_eq_lem_7168 (h : ComplexAnalyticNs12 W) {i : ν} {x : ν →
    ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ matrixDetAbsDef i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [matrix_linear_eq_of_matrix_lem_260 W hx, matrix_linear_eq_lem_124 x, add_dotProduct, single_dotProduct,
    Function.update_self,
    matrix_linear_eq_lem_124, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem combinatorics_graph_prop_of_matrix_lem_26 (h : ComplexAnalyticNs12 W) (i : ν) :
    ComplexAnalyticNs12 (matrixDetAbsDef i W) := by
  have hs := matrix_linear_eq_zero_lem_988 h.1 i
  have hτ := matrix_det_ne_zero_lem_84 h i
  have hp := matrix_linear_lt_lem_98 h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) :
    star y ⬝ᵥ Ω.map im *ᵥ y = (matrixDef_856 y ⬝ᵥ Ω *ᵥ matrixDef_856 y).im := by
    rw [matrix_linear_eq_lem_6356, matrix_linear_eq_lem_6370, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : matrixDef_856 x' i = 0 := by simp [matrixDef_856, hx']
  have e1 : matrixDef_856 x = Function.update (matrixDef_856 x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, matrixDef_856, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ matrixDef_856 x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ matrixDef_856 x') i) / W i i, by field_simp; ring⟩
  have e2 : matrixDef_856 (x' + Pi.single i s.re) = matrixDef_856 x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, matrixDef_856]
  have matrix_linear_eq_lem_9940 : matrixDef_856 x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ matrixDef_856 x') i := by
    rw [matrix_linear_eq_of_matrix_lem_204 h.1, single_dotProduct]
  have matrix_linear_eq_lem_662 : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (matrixDetAbsDef i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 *
        (W i i).im := by
    rw [form, form, e1, matrix_linear_eq_lem_7168 h hx, e2, mulVec_add, add_dotProduct,
      dotProduct_add, matrix_linear_eq_lem_9940,
      single_dotProduct, Pi.add_apply, matrix_linear_eq_lem_662, hs',
      show ((x i : ℂ) - s * W i i - x i) ^ 2 / W i i = s * s * W i i by field_simp; ring]
    simp
    ring
  rw [key]
  by_cases hy : x' + Pi.single i s.re = 0
  · have core_arithmetic_eq_of_has_deriv_lem_2 : s.re = 0 := by simpa [hx'] using congrFun hy i
    have h0 : x' = 0 := by simpa   [core_arithmetic_eq_of_has_deriv_lem_2] using hy
    have core_arithmetic_eq_of_has_deriv_lem : s.im ≠ 0 := fun core_arithmetic_eq_of_has_deriv_lem => hx0 <| funext fun j => by
      have hs0 : s = 0 := Complex.ext core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
      by_cases hj : j = i
      · have : matrixDef_856 (0          : ν → ℝ) = 0 := by funext k; simp [matrixDef_856]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using  hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem matrix_linear_eq_lem_8382 {i : ν} (hτ : W i i ≠ 0) :
    matrixDetAbsDef i (matrixDetAbsDef i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [matrixDetAbsDef, hj, hk] <;> field_simp
  ring

theorem matrix_linear_exists_lem_1062 (h : ComplexAnalyticNs12 W) (i : ν) :
    ∃ Z, ComplexAnalyticNs12 Z ∧ matrixDetAbsDef i Z = W := by
  have h2 := combinatorics_graph_prop_of_matrix_lem_26 (combinatorics_graph_prop_of_matrix_lem_26 h i) i
  refine ⟨_, combinatorics_graph_prop_of_matrix_lem_26 h2 i, ?_⟩
  rw [matrix_linear_eq_lem_8382 (matrix_det_ne_zero_lem_84 h2 i), matrix_linear_eq_lem_8382 (matrix_det_ne_zero_lem_84 h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def coreArithmeticDef_1718 (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem core_arithmetic_eq_lem_23194 (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add,
    matrix_linear_eq_of_matrix_lem_204 h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem core_arithmetic_eq_lem_25280 (h : ComplexAnalyticNs12 W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ matrixMatrixDef_230 i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := matrix_det_ne_zero_lem_84 h i
  have e : matrixMatrixDef_230 i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [matrix_linear_eq_of_matrix_lem_254]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, matrix_linear_eq_of_matrix_lem_204 h.1,
    single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem core_arithmetic_eq_zero_of_sum_lem_8 (h : ComplexAnalyticNs12 W) (i : ν) (z : ν → ℂ) : matrixSumMatrixDef_28 W z = ∑' m :
    {m : ν → ℤ // m i = 0},
    wittSubspaceDef_304 ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := abs_sum_le_of_matrix_lem_2 h.2
  have hs : Summable fun l : ν → ℤ =>
    wittSubspaceDef_304 ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (exp_abs_sum_eq_lem_6.mul_left _) fun l =>
      norm_prod_le_of_mvpoly_poly_lem (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by
        simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [matrixSumMatrixDef_28, ← (coreArithmeticDef_1718 i).tsum_eq]
  refine ((coreArithmeticDef_1718 i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((coreArithmeticDef_1718 i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i
    (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [coreArithmeticDef_1718, m.2]
    · simp [coreArithmeticDef_1718, hj]
  simp only [Function.comp_apply, e]
  rw [core_arithmetic_eq_lem_23194 h.1, matrix_linear_eq_lem_13108, jacobiTheta₂_term]
  simp only [wittSubspaceDef_304]
  congr 2
  ring

private theorem core_arithmetic_eq_lem_25500 (h : ComplexAnalyticNs12 W) (i : ν) (z : ν → ℂ) :
    matrixSumMatrixDef_28 W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * wittSubspaceDef_304 (-(z i ^ 2 / W i i)) * matrixSumMatrixDef_28
      (matrixDetAbsDef i W) (matrixMatrixDef_230 i W *ᵥ z) := by
  have h0 := matrix_det_ne_zero_lem_84 h i
  rw [core_arithmetic_eq_zero_of_sum_lem_8 h i, core_arithmetic_eq_zero_of_sum_lem_8 (combinatorics_graph_prop_of_matrix_lem_26 h i) i,
    ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : matrixDetAbsDef i W *ᵥ x = matrixMatrixDef_230 i W *ᵥ W *ᵥ x := by
    have e := matrix_linear_eq_of_matrix_lem_260 W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, matrix_linear_eq_of_matrix_lem_254]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : matrixDetAbsDef i W i i = -1 / W i i := by simp [matrixDetAbsDef]
  have matrix_linear_eq_lem_9940 : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = wittSubspaceDef_304
    (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [wittSubspaceDef_304]
    congr 1
    ring
  have matrix_linear_eq_lem_662 : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ matrixMatrixDef_230 i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [core_arithmetic_eq_lem_25280 h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, matrix_linear_eq_lem_9940, ← mulVec_smul, ← mulVec_add, matrix_linear_eq_of_matrix_lem_254,
    matrix_linear_eq_of_matrix_lem_254,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have matrix_linear_eq_lem_8308 := congrArg wittSubspaceDef_304 matrix_linear_eq_lem_662
  rw [matrix_linear_eq_lem_13108, matrix_linear_eq_lem_13108] at matrix_linear_eq_lem_8308
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i)
    (-1 / W i i)) * matrix_linear_eq_lem_8308

theorem core_arithmetic_prop_lem_1750 (h : ComplexAnalyticNs12 W) (i : ν) :
    (matrixLinearDef_1172 i).MatrixLinearNs1850 W (matrixDetAbsDef i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := matrix_det_ne_zero_lem_84 h i
  refine ⟨one_div_ne_zero ?_, ⟨matrixMatrixDef_230 i W, ?_, matrix_linear_eq_lem_8930 h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [matrix_det_eq_lem_268, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ),
      cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : core_arithmetic_eq_lem_118 2 (matrixLinearDef_1172 i).det_eq_lem_278 = 0 := by
      rw [show (matrixLinearDef_1172 i).det_eq_lem_278 = 0 from rfl]
      ext j <;> simp [core_arithmetic_eq_lem_118, wittSubspaceDef_170]
    have e1 : matrixDef_856 ((matrixLinearDef_1172 i).map a).1 = matrixDef_856 a.1 + Pi.single i
      (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((matrixLinearDef_1172 i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [matrixDef_856]
      · simp [matrixDef_856, hj]
    have e2 : matrixDef_856 a.1 ⬝ᵥ matrixDef_640 W a + -(matrixDef_640 W a i ^ 2 / W i i) =
        matrixDef_856 ((matrixLinearDef_1172 i).map a).1 ⬝ᵥ matrixMatrixDef_230 i W *ᵥ matrixDef_640 W a := by
      have matrix_linear_eq_lem_9940 : matrixDef_640 W a i = (W *ᵥ matrixDef_856 a.1) i + a.2 i := rfl
      rw [core_arithmetic_eq_lem_25280 h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, matrix_linear_eq_lem_9940, matrixDef_856,
        MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, complex_analytic_prop_lem_48, add_zero, matrixDef_518, matrixDef_518, matrix_linear_eq_lem_8930 h,
      core_arithmetic_eq_lem_25500 h i, ← e2, matrix_linear_eq_lem_13108]
    simp only [wittSubspaceDef_82, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero,
      mul_zero, matrix_linear_ne_zero_lem_794]
    ring

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem CoreArithmeticNs22.core_arithmetic_eq_lem_114 (n : ℕ) (a : MatrixStruct42 ν) : CoreArithmeticNs22 n a a :=
  ⟨0, by rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_zero_lem_726, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem CoreArithmeticNs22.trans {n : ℕ} {a b c : MatrixStruct42 ν} (h : CoreArithmeticNs22 n a b)
    (h' : CoreArithmeticNs22 n b c) :
    CoreArithmeticNs22 n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by
    rw [← sub_add_sub_cancel a b c, hl, hl', core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, core_arithmetic_lt_lem_298,
      smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem CoreArithmeticNs22.core_arithmetic_prop_lem_3772 {n : ℕ} {a b : MatrixStruct42 ν} (hn : Even n) (h0 : n ≠ 0)
    (h : CoreArithmeticNs22 2 a b) :
    CoreArithmeticNs22 n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have linear_recurrence_eq_lem_476 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, core_arithmetic_eq_zero_lem_986, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem CombinatoricsGraphNs704.core_arithmetic_exists_lem_1278 (γ : CombinatoricsGraphNs704 ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (core_arithmetic_eq_lem_118 M l) = core_arithmetic_eq_lem_118 M l' := by
  obtain ⟨l', hl⟩ :=
    ((γ.prop_fld_1958 M (core_arithmetic_eq_lem_118 M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.core_arithmetic_prop_lem_3772 hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem CombinatoricsGraphNs704.core_arithmetic_eq_lem_7642 : ∃ γ : CombinatoricsGraphNs704 ν, ∀ Ω, γ.CoreArithmeticNs3616 Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, CoreArithmeticNs22.core_arithmetic_eq_lem_114 _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem CombinatoricsGraphNs704.core_arithmetic_prop_lem_3570 (γ δ : CombinatoricsGraphNs704 ν) :
    ∃ ε : CombinatoricsGraphNs704 ν, ∀ Ω W Z, γ.CoreArithmeticNs3616 Ω W → δ.CoreArithmeticNs3616 W Z → ε.CoreArithmeticNs3616 Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.prop_fld_1958 n _ _).trans (γ.prop_fld_1958 n a a'),
    ((δ.prop_fld_1958 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.matrix_norm_ne_zero_lem, δ.matrix_norm_ne_zero_lem, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.core_arithmetic_exists_lem_1278 hM h0 l
      rw [mul_pow, hl, γ.combinatorics_graph_eq_lem_258 M l hM, δ.combinatorics_graph_eq_lem_258 M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end CoreArithmeticNs2522

end
