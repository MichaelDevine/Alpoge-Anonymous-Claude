import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNs194
import Proofs.MatrixLinear.KMatrixLinearEqPart3

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def matrixMatrixDef_230 (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
theorem matrix_linear_eq_lem_124 {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem matrix_linear_eq_lem_464 (i : ν) (a b : V ν) :
    sym (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = sym a b := by
  simp only [sym, matrix_linear_eq_lem_124, add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single,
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
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, polynomial_rings_ne_zero_of_matrix_abs_lem]⟩
  prop_fld_32 l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, polynomial_rings_ne_zero_of_matrix_abs_lem]⟩
  sym_map := matrix_linear_eq_lem_464 i

omit [Fintype ν] [DecidableEq ν] in
theorem matrix_linear_lt_lem_98 (h : MatrixLinearNs1282 W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem matrix_det_ne_zero_lem_84 (h : MatrixLinearNs1282 W) (i : ν) : W i i ≠ 0 := fun h0 => by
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
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i (((W *ᵥ x) i - s) / W i i) := by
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

theorem matrix_linear_eq_lem_10798 (h : MatrixLinearNs1282 W) (i : ν) (a : V ν) :
    convex_measure_exists_lem_240 (matrixDetAbsDef i W) ((matrixLinearDef_1172 i).map a) = matrixMatrixDef_230 i W *ᵥ convex_measure_exists_lem_240 W a := by
  have hτ := matrix_det_ne_zero_lem_84 h i
  have hx : Function.update (artinGaloisDef_132 a.1) i 0 i = 0 := Function.update_self ..
  have e1 : artinGaloisDef_132 ((matrixLinearDef_1172 i).map a).1 = Function.update (Function.update (artinGaloisDef_132 a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, artinGaloisDef_132, matrixLinearDef_1172]
  have e2 : artinGaloisDef_132 ((matrixLinearDef_1172 i).map a).2 = Function.update (artinGaloisDef_132 a.2) i (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, artinGaloisDef_132, matrixLinearDef_1172]
  have matrix_linear_eq_lem_9940 (j : ν) : (W *ᵥ Function.update (artinGaloisDef_132 a.1) i 0) j = (W *ᵥ artinGaloisDef_132 a.1) j - W j i * a.1 i := by
    rw [matrix_linear_eq_lem_124, mulVec_add]
    simp [artinGaloisDef_132]; ring
  funext j
  rw [matrix_linear_eq_of_matrix_lem_254, convex_measure_exists_lem_240, e1, e2, matrix_linear_eq_of_matrix_lem_260 W hx]
  by_cases hj : j = i
  · subst hj
    simp only [convex_measure_exists_lem_240, Pi.add_apply, Function.update_self, matrix_linear_eq_lem_9940, ite_true, artinGaloisDef_132]
    field_simp; ring
  · simp only [convex_measure_exists_lem_240, Pi.add_apply, Function.update_of_ne hj, matrix_linear_eq_lem_9940, hj, ite_false, artinGaloisDef_132]
    field_simp; ring

omit [Fintype ν] in
theorem matrix_linear_eq_zero_lem_988 (h : W.IsSymm) (i : ν) : (matrixDetAbsDef i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [matrixDetAbsDef, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem matrix_linear_eq_lem_7168 (h : MatrixLinearNs1282 W) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ matrixDetAbsDef i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [matrix_linear_eq_of_matrix_lem_260 W hx, matrix_linear_eq_lem_124 x, add_dotProduct, single_dotProduct, Function.update_self,
    matrix_linear_eq_lem_124, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem combinatorics_graph_prop_of_matrix_lem_26 (h : MatrixLinearNs1282 W) (i : ν) : MatrixLinearNs1282 (matrixDetAbsDef i W) := by
  have hs := matrix_linear_eq_zero_lem_988 h.1 i
  have hτ := matrix_det_ne_zero_lem_84 h i
  have hp := matrix_linear_lt_lem_98 h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) : star y ⬝ᵥ Ω.map im *ᵥ y = (artinGaloisDef_132 y ⬝ᵥ Ω *ᵥ artinGaloisDef_132 y).im := by
    rw [matrix_linear_eq_lem_8408, matrix_linear_eq_lem_12622, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : artinGaloisDef_132 x' i = 0 := by simp [artinGaloisDef_132, hx']
  have e1 : artinGaloisDef_132 x = Function.update (artinGaloisDef_132 x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, artinGaloisDef_132, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ artinGaloisDef_132 x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ artinGaloisDef_132 x') i) / W i i, by field_simp; ring⟩
  have e2 : artinGaloisDef_132 (x' + Pi.single i s.re) = artinGaloisDef_132 x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, artinGaloisDef_132]
  have matrix_linear_eq_lem_9940 : artinGaloisDef_132 x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ artinGaloisDef_132 x') i := by
    rw [matrix_linear_eq_lem_12170 h.1, single_dotProduct]
  have matrix_linear_eq_lem_662 : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (matrixDetAbsDef i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 * (W i i).im := by
    rw [form, form, e1, matrix_linear_eq_lem_7168 h hx, e2, mulVec_add, add_dotProduct, dotProduct_add, matrix_linear_eq_lem_9940,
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
      · have : artinGaloisDef_132 (0 : ν → ℝ) = 0 := by funext k; simp [artinGaloisDef_132]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using  hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem matrix_linear_eq_lem_8382 {i : ν} (hτ : W i i ≠ 0) : matrixDetAbsDef i (matrixDetAbsDef i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [matrixDetAbsDef, hj, hk] <;> field_simp
  ring

theorem matrix_linear_exists_lem_1062 (h : MatrixLinearNs1282 W) (i : ν) : ∃ Z, MatrixLinearNs1282 Z ∧ matrixDetAbsDef i Z = W := by
  have h2 := combinatorics_graph_prop_of_matrix_lem_26 (combinatorics_graph_prop_of_matrix_lem_26 h i) i
  refine ⟨_, combinatorics_graph_prop_of_matrix_lem_26 h2 i, ?_⟩
  rw [matrix_linear_eq_lem_8382 (matrix_det_ne_zero_lem_84 h2 i), matrix_linear_eq_lem_8382 (matrix_det_ne_zero_lem_84 h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end CoreArithmeticNs2522
