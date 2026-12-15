import Proofs.MatrixLinear.MatrixLinearNs826MatrixDetPrime
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.CoreArithmetic.CoreArithmeticNs1438Sum340
import Proofs.MatrixLinear.GTau2
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs1062
open Matrix Filter Topology PureShimura.L NormedSpace
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {x y Y Y' : Fin n → ℝ} {Q T : CoreArithmeticNs1920 n ℝ} {s t : ℝ}
theorem poly_exists_lem_24 (h : Q.PosDef) (h' : (Q * T).PosSemidef) : 0 ≤ T.trace := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 h (T := T) (by
    have : (Q * T)ᵀ = Q * T := h'.1
    rwa [transpose_mul, show Qᵀ = Q from h.1] at this)
  refine (c.tr id fun a m => ?_).trans_eq (congrArg trace c.id)
  obtain ⟨v, z, e⟩ := c.norm_le_of_matrix_abs_lem_2 a m
  have := h'.dotProduct_mulVec_nonneg v
  rw [← mulVec_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact (mul_nonneg_iff_of_pos_right (h.dotProduct_mulVec_pos z)).1 this
theorem matrix_linear_le_lem_2112 (c : MatrixLinearNs1762 Q T) {u v : ℝ → ℝ} (h : ∀ a b, 0 ≤ (u a - u b) * (v a - v b)) :
    (c.F u).trace * (c.F v).trace ≤ n * (c.F (u * v)).trace := by
  have k : ∀ p q r s : ℝ, (∀ a, 0 ≤ p * (u a * v a) - q * u a - r * v a + s * 1) →
      0 ≤ p * (c.F (u * v)).trace - q * (c.F u).trace - r * (c.F v).trace + s * n := fun p q r s h => by
    simpa only [map_add, map_sub, map_smul, map_one, trace_add, trace_sub, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul] using c.tr (p • (u * v) - q • u - r • v + s • 1) fun a _ => h a
  linarith [k n (c.F v).trace (c.F u).trace (c.F (u * v)).trace fun a => by
    linarith [k 1 (v a) (u a) (u a * v a) fun b => by linarith [h a b]]]
theorem matrix_linear_eventually_of_cont_lem_8 {X : Type} [TopologicalSpace X] {M : X → CoreArithmeticNs1920 n ℝ} (c : Continuous M) {a : X} (h : (M a).PosDef) :
    ∀ᶠ b in 𝓝 a, (M b).IsHermitian → (M b).PosDef := by
  refine ((isCompact_sphere (0 : IsPolynomialRingsEqPred490 n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ M x *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (h.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))).mono fun x a p =>
        .of_dotProduct_mulVec_pos p fun v d => ?_
  have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem matrix_linear_eq_lem_8948 (h : y ∈ matrix_linear_nonempty_lem_12 L) (v : IsPolynomialRingsEqPred490 n ℝ) : exp (ad L ℝ (Real.pi • y)) *ᵥ v = matrixDef_210 L y *ᵥ v := by
  have h1 := congrArg (· *ᵥ v) h.1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec] at h1
  rw [matrix_linear_eq_zero_lem_1314, matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  generalize ad L ℝ y = A at h1
  refine dotProduct_eq _ _ fun u => ?_
  have d := fun t => ((CombinatoricsGraphNs1064.G.has_deriv_eq_of_matrix_lem_6 A u v t).fun_add (((Real.hasDerivAt_sin t).fun_mul
    (CombinatoricsGraphNs1064.G.has_deriv_eq_of_matrix_lem_6 A u (A *ᵥ v) t)).fun_add (((Real.hasDerivAt_cos t).const_add 1).fun_mul
      (CombinatoricsGraphNs1064.G.has_deriv_eq_of_matrix_lem_6 A u (A *ᵥ A *ᵥ v) t)))).congr_deriv (g' := 0) (by rw [h1, mulVec_neg, dotProduct_neg]; ring)
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) Real.pi 0
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [dotProduct_comm _ u, dotProduct_comm _ u, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith
variable (L) in
def deriv_mem_lem_36 (x y : IsPolynomialRingsEqPred490 n ℝ) : ℝ := (matrixDef_210 L x * matrixDef_210 L y).trace
variable (L) in
def suppSumProdDef (y Y : IsPolynomialRingsEqPred490 n ℝ) : IsPolynomialRingsEqPred490 n ℝ := exp (ad L ℝ Y) *ᵥ y
def complexAnalyticDef_42 (t a : ℝ) : ℝ := Real.exp (-2 * t * a)
theorem tensor_liouville_eq_lem_242 (s t : ℝ) : complexAnalyticDef_42 s * complexAnalyticDef_42 t = complexAnalyticDef_42 (s + t) := funext fun a => (Real.exp_add _ _).symm.trans (by
  unfold complexAnalyticDef_42
  ring_nf)
theorem artin_galois_iff_lem_36 : suppSumProdDef L y 0 = y := by rw [suppSumProdDef, sum_eq_zero_lem_176, NormedSpace.exp_zero, one_mulVec]
theorem matrix_linear_eq_lem_826 : deriv_mem_lem_36 L x y = deriv_mem_lem_36 L y x := trace_mul_comm _ _
theorem artin_galois_mem_lem_944 (p : MatrixLinearNs2128 L y Y) (t : ℝ) : MatrixLinearNs2128 L y (t • Y) := by rw [MatrixLinearNs2128, mulVec_smul, p, smul_neg]
theorem primeDef (h : x ∈ matrix_linear_nonempty_lem_12 L) : matrixMatrixDef_250 L x * (matrixDef_210 L x * matrixDef_210 L y) = matrixMatrixDef_250 L y := by
  rw [matrixMatrixDef_250, matrixMatrixDef_250, neg_mul, mul_assoc, ← mul_assoc (matrixDef_210 L x), matrix_linear_eq_lem_4560 h.1, one_mul]
variable (h : y ∈ matrix_linear_nonempty_lem_12 L) (p : MatrixLinearNs2128 L y Y)
include h
theorem card_eq_lem_616 : deriv_mem_lem_36 L y y = n := by rw [deriv_mem_lem_36, matrix_linear_eq_lem_4560 h.1, trace_one, Fintype.card_fin]
include p
theorem polynomial_rings_eq_lem_2166 (c : MatrixLinearNs1762 (matrixMatrixDef_250 L y) (ad L ℝ Y)) (t : ℝ) : matrixDef_210 L (suppSumProdDef L y (t • Y)) = matrixDef_210 L y * c.F (complexAnalyticDef_42 t) := by
  have := (artin_galois_mem_lem_944 p t).cont_measurable_norm_eq_lem h rfl
  rw [show -ad L ℝ (t • Y) = c.F ((-t) • id) by rw [map_smul, c.id, matrix_linear_eq_zero_lem_1314, neg_smul], c.exp, ← map_mul] at this
  rw [← one_mul (matrixDef_210 L _), ← matrix_linear_eq_lem_4560 h.1, mul_assoc, suppSumProdDef, this]
  exact congrArg (fun f => matrixDef_210 L y * c.F f) (funext fun a => (Real.exp_add _ _).symm.trans (congrArg Real.exp (by
    simp only [Pi.smul_apply, id, smul_eq_mul]
    ring)))
theorem polynomial_rings_exists_lem_22 (c : MatrixLinearNs1762 (matrixMatrixDef_250 L y) (ad L ℝ Y)) (s t : ℝ) : deriv_mem_lem_36 L (suppSumProdDef L y (s • Y)) (suppSumProdDef L y (t • Y)) = (c.F (complexAnalyticDef_42 (t - s))).trace := by
  rw [deriv_mem_lem_36, polynomial_rings_eq_lem_2166 h p c t, show complexAnalyticDef_42 t = complexAnalyticDef_42 s * complexAnalyticDef_42 (t - s) by rw [tensor_liouville_eq_lem_242, add_sub_cancel], map_mul, ← mul_assoc (matrixDef_210 L y),
    ← polynomial_rings_eq_lem_2166 h p, ← mul_assoc, show matrixDef_210 L (suppSumProdDef L y (s • Y)) * _ = 1 from matrix_linear_eq_lem_4560 ((artin_galois_mem_lem_944 p s).matrix_linear_exists_lem_1366 h).1, one_mul]
theorem conv (hx : x ∈ matrix_linear_nonempty_lem_12 L) {r : ℝ} (a : deriv_mem_lem_36 L x y < r) (b : deriv_mem_lem_36 L x (suppSumProdDef L y Y) < r) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    deriv_mem_lem_36 L x (suppSumProdDef L y (t • Y)) < r := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  have h1 : ∀ f : ℝ → ℝ, (∀ a, 0 ≤ f a) → 0 ≤ (matrixDef_210 L x * matrixDef_210 L y * c.F f).trace := fun f hf => poly_exists_lem_24 (matrix_linear_eq_lem_5762 hx) (by
    convert (matrix_linear_eq_lem_5762 h).posSemidef.conjTranspose_mul_mul_same (c.F (Real.sqrt ∘ f)) using 1
    rw [conjTranspose_eq_transpose_of_trivial, c.sym, mul_assoc (matrixMatrixDef_250 L y), ← map_mul, ← mul_assoc, primeDef hx]
    exact congrArg (fun f => matrixMatrixDef_250 L y * c.F f) (funext fun a => (Real.mul_self_sqrt (hf a)).symm))
  have h2 := h1 ((1 - t) • 1 + t • complexAnalyticDef_42 1 - complexAnalyticDef_42 t) fun a => by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-2 * 1 * a)) (sub_nonneg.2 t1) t0 (sub_add_cancel _ _)
    rw [Real.exp_zero, show (1 - t) • (0 : ℝ) + t • (-2 * 1 * a) = -2 * t * a by simp only [smul_eq_mul]; ring] at this
    exact sub_nonneg.2 this
  simp only [map_add, map_sub, map_smul, map_one, mul_add, mul_sub, mul_smul_comm, mul_one, mul_assoc, ← polynomial_rings_eq_lem_2166 h p c,
    trace_add, trace_sub, trace_smul, one_smul] at h2
  exact (sub_nonneg.1 h2).trans_lt (convex_Iio r a b (sub_nonneg.2 t1) t0 (sub_add_cancel _ _))
theorem matrix_linear_le_lem_876 (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    deriv_mem_lem_36 L y (suppSumProdDef L y (s • Y)) * deriv_mem_lem_36 L (suppSumProdDef L y (s • Y)) (suppSumProdDef L y Y) ≤ n * deriv_mem_lem_36 L y (suppSumProdDef L y Y) := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  have k : ∀ t, 0 ≤ t → Antitone (complexAnalyticDef_42 t) := fun t t0 a b l =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left l (by linarith))
  have := matrix_linear_le_lem_2112 c (u := complexAnalyticDef_42 (s - 0)) (v := complexAnalyticDef_42 (1 - s)) fun a b => (le_total a b).elim
    (fun l => mul_nonneg (sub_nonneg.2 (k _ (by linarith) l)) (sub_nonneg.2 (k _ (by linarith) l)))
    fun l => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (k _ (by linarith) l)) (sub_nonpos.2 (k _ (by linarith) l))
  rwa [tensor_liouville_eq_lem_242, show s - 0 + (1 - s) = 1 - 0 by ring, ← polynomial_rings_exists_lem_22 h p, ← polynomial_rings_exists_lem_22 h p, ← polynomial_rings_exists_lem_22 h p, zero_smul, one_smul, artin_galois_iff_lem_36] at this
theorem low : n + Y ⬝ᵥ matrixMatrixDef_250 L y *ᵥ Y ≤ deriv_mem_lem_36 L y (suppSumProdDef L y Y) := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  have k : ∀ x : ℝ, 0 ≤ x → 2 + x ^ 2 / 2 ≤ Real.exp x + Real.exp (-x) := fun x x0 => by
    linarith [Real.quadratic_le_exp_of_nonneg x0, Real.add_one_le_exp (-x)]
  have := c.tr (complexAnalyticDef_42 (1 - 0) + complexAnalyticDef_42 (0 - 1) - (2 : ℝ) • 1 - (2 : ℝ) • (id * id)) fun a _ => by
    show 0 ≤ Real.exp _ + Real.exp _ - 2 * 1 - 2 * (a * a)
    rw [show -2 * (1 - 0) * a = -(2 * a) by ring, show -2 * (0 - 1) * a = 2 * a by ring]
    rcases le_total 0 a with l | l
    · linarith [k (2 * a) (by linarith)]
    · have := k (-(2 * a)) (by linarith)
      rw [neg_neg] at this
      linarith
  simp only [map_add, map_sub, map_smul, map_one, map_mul, c.id, trace_add, trace_sub, trace_smul, trace_one,
    Fintype.card_fin, smul_eq_mul, ← polynomial_rings_exists_lem_22 h p c, zero_smul, one_smul, artin_galois_iff_lem_36, ← matrix_linear_eq_lem_12614] at this
  rw [matrix_linear_eq_lem_826 (y := y)] at this
  rw [matrixMatrixDef_250, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg]
  linarith
theorem inj (p' : MatrixLinearNs2128 L y Y') (e : suppSumProdDef L y Y = suppSumProdDef L y Y') : Y = Y' := by
  obtain ⟨d⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (T := matrixDef_210 L y * matrixDef_210 L (suppSumProdDef L y Y)) (by
    rw [← show (matrixMatrixDef_250 L y)ᵀ = matrixMatrixDef_250 L y from (matrix_linear_eq_lem_5762 h).1, ← transpose_mul, primeDef h, show (matrixMatrixDef_250 L y)ᵀ = matrixMatrixDef_250 L y from (matrix_linear_eq_lem_5762 h).1, primeDef h]
    exact (matrix_linear_eq_lem_5762 (p.matrix_linear_exists_lem_1366 h)).1)
  have k : ∀ Z, MatrixLinearNs2128 L y Z → suppSumProdDef L y Y = suppSumProdDef L y Z → d.F Real.log = ad L ℝ ((-2 : ℝ) • Z) := fun Z q e => by
    obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (q.sym h)
    have := polynomial_rings_eq_lem_2166 h q c 1
    rw [one_smul] at this
    refine c.ext' fun a _ v core_arithmetic_eq_lem_15176 => ?_
    rw [d.matrix_linear_exists_lem_20 (a := complexAnalyticDef_42 1 a) (by rw [e, this, ← mul_assoc, matrix_linear_eq_lem_4560 h.1, one_mul, c.matrix_linear_exists_lem_20 core_arithmetic_eq_lem_15176]), complexAnalyticDef_42, Real.log_exp, matrix_linear_eq_zero_lem_1314,
      smul_mulVec, core_arithmetic_eq_lem_15176, smul_smul, mul_one]
  exact smul_right_injective _ (by norm_num) (matrix_inj_exists_lem h ((k Y p rfl).symm.trans (k Y' p' e)))
end PureShimura.MatrixLinearNs826.MatrixLinearNs1062
