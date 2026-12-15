import Proofs.MatrixLinear.CoreArithmeticNs3740CardIff18
import Proofs.MatrixLinear.PolynomialRingsNs1000MatrixLinearEq
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.MatrixLinear.MatrixLinearNs1484SumEq20

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.A
open Matrix Complex PureShimura.L
open W (IsMvpolyPolyIdealMemPred8 CoreArithmeticNs4008)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (matrix_linear_le_lem_12 computable_eq_lem_48 E mvpoly_poly_coeff_le_lem_62 IsCoreArithmeticEqPred2272 norm_mem_lem)
open Z.PolynomialRingsNs1000 (matrix_eq_lem_2484 matrix_eq_lem_1016 det_eq_lem_268 combinatorics_graph_eq_lem_684 det_eq_lem_216 combinatorics_graph_exists_lem_284)

section
variable {n : ℕ} {L L' : MatrixMatrixSumStruct n} {g g' : CoreArithmeticNs1920 n ℝ} {a a' x : IsPolynomialRingsEqPred490 n ℝ} {m : a ∈ matrix_linear_nonempty_lem_12 L} {m' : a' ∈ matrix_linear_nonempty_lem_12 L'}
structure Is (L L' : MatrixMatrixSumStruct n) (g g' : CoreArithmeticNs1920 n ℝ) : Prop where
  e : g * g' = 1
  h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g
variable (i : Is L L' g g')
include i
lemma Is.e' : g' * g = 1 := mul_eq_one_comm.1 i.e
lemma Is.core_arithmetic_mem_lem_6 (x : IsPolynomialRingsEqPred490 n ℝ) : g' *ᵥ g *ᵥ x = x := by rw [mulVec_mulVec, i.e', one_mulVec]
lemma Is.ad (x : IsPolynomialRingsEqPred490 n ℝ) : ad L' ℝ (g *ᵥ x) = g * ad L ℝ x * g' := by rw [i.h, mul_assoc, i.e, mul_one]
lemma Is.symm : Is L' L g' g := ⟨i.e', fun x => by
  have := i.ad (g' *ᵥ x)
  rw [mulVec_mulVec, i.e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, i.e', one_mul]⟩
lemma Is.mul {L'' : MatrixMatrixSumStruct n} {k k' : CoreArithmeticNs1920 n ℝ} (j : Is L' L'' k k') : Is L L'' (k * g) (g' * k') :=
  ⟨by rw [mul_assoc, ← mul_assoc g, i.e, one_mul, j.e], fun x => by
    rw [mul_assoc, i.h, ← mul_assoc, j.h, mulVec_mulVec, mul_assoc]⟩
lemma Is.matrix_linear_prop_of_mvpoly_poly_lem_2 (h : g *ᵥ a ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L' a') (m : a ∈ matrix_linear_nonempty_lem_12 L) (k : x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L a) : g *ᵥ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L' a' := by
  rw [PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2, connectedComponentIn_eq h]
  exact (isPreconnected_connectedComponentIn.image (g *ᵥ ·) (continuous_const.matrix_mulVec
    continuous_id).continuousOn).subset_connectedComponentIn ⟨a, mem_connectedComponentIn m, rfl⟩ (by
      rintro _ ⟨z, b, rfl⟩
      exact matrix_linear_mem_lem_48 i.e' i.symm.h ((i.core_arithmetic_mem_lem_6 z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, k, rfl⟩
lemma Is.abs_le_of_sum_lem (h : g *ᵥ a ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L' a') (m : a ∈ matrix_linear_nonempty_lem_12 L) (m' : a' ∈ matrix_linear_nonempty_lem_12 L') : g' *ᵥ a' ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L a :=
  i.symm.matrix_linear_prop_of_mvpoly_poly_lem_2 (a := g *ᵥ a) (by rw [i.core_arithmetic_mem_lem_6]; exact mem_connectedComponentIn m) (connectedComponentIn_subset _ _ h)
    ((connectedComponentIn_eq h).subset (mem_connectedComponentIn m'))
lemma Is.matrix_linear_mem_lem_2370 : gᵀ * matrix_linear_mem_lem_2370 L' ℝ * g = matrix_linear_mem_lem_2370 L ℝ := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, ← mul_one (_ * _), ← i.e,
    ← mul_assoc, trace_mul_comm, mul_assoc, ← i.h, ← mul_assoc _ g, ← i.h, mul_assoc g, ← mul_assoc g', i.e', one_mul]
lemma Is.euclid_norm_eq_lem_8 (y v : IsPolynomialRingsEqPred490 n ℝ) : euclid_norm_eq_lem_8 ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ v) = euclid_norm_eq_lem_8 ⟨n, L, a, m⟩ y v := by
  have p := (SemiconjBy.pow_right (i.h y) 2).eq
  unfold CoreArithmeticNs3740.euclid_norm_eq_lem_8 PolynomialRingsNs280.exp_norm_exists_lem_6
  dsimp only
  rw [mulVec_mulVec, ← vecMul_transpose g v, ← dotProduct_mulVec, mulVec_mulVec, ← i.matrix_linear_mem_lem_2370]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]
lemma Is.mvpoly_poly_eq_lem_1066 : g.map ofReal * g'.map ofReal = 1 :=
  (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [i.e, Matrix.map_one _ (map_zero _) (map_one _)])
def Is.val_lt_lem_128 : CoreArithmeticNs1920 n ℂ →ₐ[ℂ] CoreArithmeticNs1920 n ℂ where
  toFun M := g.map ofReal * M * g'.map ofReal
  map_one' := by rw [mul_one, i.mvpoly_poly_eq_lem_1066]
  map_mul' M N := by simp only [mul_assoc, CombinatoricsGraphNs1064.P.matrix_eq_lem_1374 i.symm.mvpoly_poly_eq_lem_1066, one_mul]
  map_zero' := by simp
  map_add' M N := by rw [mul_add, add_mul]
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, i.mvpoly_poly_eq_lem_1066]
lemma Is.core_arithmetic_eq_lem_9248 (M : CoreArithmeticNs1920 n ℂ) : i.val_lt_lem_128 M = g.map ofReal * M * g'.map ofReal := rfl
lemma Is.det_eq_lem_300 (M : CoreArithmeticNs1920 n ℂ) (v : IsPolynomialRingsEqPred490 n ℂ) : i.val_lt_lem_128 M *ᵥ g.map ofReal *ᵥ v = g.map ofReal *ᵥ M *ᵥ v := by
  rw [mulVec_mulVec, mulVec_mulVec, i.core_arithmetic_eq_lem_9248, mul_assoc, i.symm.mvpoly_poly_eq_lem_1066, mul_one]
lemma Is.det_eq_lem_110 (M : CoreArithmeticNs1920 n ℂ) : (i.val_lt_lem_128 M).det = M.det := by
  rw [i.core_arithmetic_eq_lem_9248, det_mul_comm, ← mul_assoc, i.symm.mvpoly_poly_eq_lem_1066, one_mul]
lemma Is.matrix_eq_lem_866 (M : CoreArithmeticNs1920 n ℂ) : (i.val_lt_lem_128 M)⁻¹ = i.val_lt_lem_128 M⁻¹ := by
  rw [i.core_arithmetic_eq_lem_9248, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i.mvpoly_poly_eq_lem_1066, inv_eq_left_inv i.mvpoly_poly_eq_lem_1066, i.core_arithmetic_eq_lem_9248, mul_assoc]
lemma Is.matrix_eq_lem_2710 (h : CoreArithmeticNs1920 n ℝ) : (g * h * g').map ofReal = i.val_lt_lem_128 (h.map ofReal) := by
  rw [i.core_arithmetic_eq_lem_9248]
  exact (Matrix.map_mul (f := ofRealHom)).trans (congrArg (· * _) (Matrix.map_mul (f := ofRealHom)))
lemma Is.cont_eq_lem_14 (Z : IsPolynomialRingsEqPred490 n ℂ) : PureShimura.ad L' ℂ (g.map ofReal *ᵥ Z) = i.val_lt_lem_128 (PureShimura.ad L ℂ Z) := by
  have r : ∀ x, PureShimura.ad L' ℂ (g.map ofReal *ᵥ mvpoly_poly_eq_lem_10 x) = i.val_lt_lem_128 (PureShimura.ad L ℂ (mvpoly_poly_eq_lem_10 x)) := fun x => by
    rw [← matrix_linear_eq_of_matrix_lem_1158, matrix_eq_lem_400, matrix_eq_lem_400, i.ad, i.matrix_eq_lem_2710]
  rw [show Z = mvpoly_poly_eq_lem_10 (fun j => (Z j).re) + I • mvpoly_poly_eq_lem_10 fun j => (Z j).im from funext fun j =>
    (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _)), mulVec_add, mulVec_smul, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, r, r,
    map_add, map_smul]
lemma Is.pm (y : IsPolynomialRingsEqPred490 n ℝ) : PolynomialRingsNs280.pm ⟨n, L', a', m'⟩ (g *ᵥ y) = i.val_lt_lem_128 (PolynomialRingsNs280.pm ⟨n, L, a, m⟩ y) := by
  simp only [PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152, matrix_linear_eq_of_matrix_lem_1158, i.cont_eq_lem_14, map_smul, map_sub, map_pow]
lemma Is.mvpoly_poly_coeff_ne_zero_lem (y : IsPolynomialRingsEqPred490 n ℝ) : PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem ⟨n, L', a', m'⟩ (g *ᵥ y) = i.val_lt_lem_128 (PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem ⟨n, L, a, m⟩ y) := by
  simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.artinGaloisDef_152, matrix_linear_eq_of_matrix_lem_1158, i.cont_eq_lem_14, map_smul, map_add, map_pow, map_neg]
lemma Is.e2 (Z : IsPolynomialRingsEqPred490 n ℂ) : PolynomialRingsNs280.e2 ⟨n, L', a', m'⟩ (g.map ofReal *ᵥ Z) = i.val_lt_lem_128 (PolynomialRingsNs280.e2 ⟨n, L, a, m⟩ Z) := by
  simp only [PolynomialRingsNs280.e2, i.cont_eq_lem_14, map_smul, map_add, map_pow, map_one]
lemma Is.co (y x : IsPolynomialRingsEqPred490 n ℝ) : PolynomialRingsNs280.co ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ PolynomialRingsNs280.co ⟨n, L, a, m⟩ y x := by
  unfold PolynomialRingsNs280.co
  rw [i.pm (m := m), i.pm (m := m), matrix_linear_eq_of_matrix_lem_1158, i.det_eq_lem_300, ← map_one i.val_lt_lem_128, ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add,
    i.matrix_eq_lem_866, i.det_eq_lem_300, mulVec_smul, map_one]
variable (b : a' = g *ᵥ a)
include b
lemma Is.detDef_26 (M : CoreArithmeticNs1920 n ℂ) (x : IsPolynomialRingsEqPred490 n ℝ) : PolynomialRingsNs280.detDef_26 ⟨n, L', a', m'⟩ (i.val_lt_lem_128 M) (g *ᵥ x) = PolynomialRingsNs280.detDef_26 ⟨n, L, a, m⟩ M x := by
  subst b
  unfold PolynomialRingsNs280.detDef_26
  rw [i.co (m := m), i.e2 (m := m), i.mvpoly_poly_coeff_ne_zero_lem (m := m), ← map_one i.val_lt_lem_128, ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, i.det_eq_lem_110,
    map_one]
lemma Is.tensorKronecker (y : IsPolynomialRingsEqPred490 n ℝ) : tensorKronecker ⟨n, L', a', m'⟩ (g *ᵥ y) = i.val_lt_lem_128 (tensorKronecker ⟨n, L, a, m⟩ y) := by
  subst b
  unfold CombinatoricsGraphNs1064.tensorKronecker
  rw [i.co (m := m), ← i.e2 (m' := m'), mulVec_neg]
  refine congrArg (fun v => PolynomialRingsNs280.e2 _ (-v)) (funext fun j => ?_)
  simp [mulVec, dotProduct]
lemma Is.artin_galois_prop_lem_1672 {f : IsPolynomialRingsEqPred490 n ℝ → ℂ} (h : PolynomialRingsNs280.ComplexAnalyticNs154 ⟨n, L', a', m'⟩ f) : PolynomialRingsNs280.ComplexAnalyticNs154 ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  subst b
  obtain ⟨φ, p, q⟩ := h
  have k := fun x => i.matrix_linear_prop_of_mvpoly_poly_lem_2 (x := x) (mem_connectedComponentIn m') m
  exact ⟨fun ξ => φ (g.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (g.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, k x hx, i.co a x⟩), fun x hx => (q _ (k x hx)).trans (congrArg φ (i.co a x))⟩
end

variable {D : PolynomialRingsNs280} {g g' : CoreArithmeticNs1920 D.n ℝ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
lemma core_arithmetic_eq_lem_15496 (a : CoreArithmeticNs1730 D g) : Is D.L D.L g g⁻¹ := ⟨mul_nonsing_inv g a.1.1, a.1.2⟩
lemma core_arithmetic_eq_lem_6522 (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (a : CoreArithmeticNs1730 D g) (h : D.ComplexAnalyticNs154 f) : D.ComplexAnalyticNs154 fun x => f (g *ᵥ x) := by
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  rw [CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 c] at h ⊢
  have k := fun v core_arithmetic_eq_lem_15176 => c.bij.2 _ (a.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1)
  exact (h.comp (fun v core_arithmetic_eq_lem_15176 => (Z.PolynomialRingsNs1000.matrix_linear_eq_lem_1184 c a core_arithmetic_eq_lem_15176).differentiableAt.differentiableWithinAt) fun v core_arithmetic_eq_lem_15176 => (k v core_arithmetic_eq_lem_15176).1).congr
    fun v core_arithmetic_eq_lem_15176 => congrArg f (k v core_arithmetic_eq_lem_15176).2.1.symm
lemma core_arithmetic_eq_lem_14624 (M : CoreArithmeticNs1920 D.n ℂ) : matrix_linear_le_lem_12 D (matrix_linear_le_lem_12 D M) = M := by
  have k : (matrix_linear_mem_lem_2370 D.L ℂ)ᴴ = matrix_linear_mem_lem_2370 D.L ℂ := Matrix.ext fun i j => (star_intCast _).trans (congrFun (congrFun matrix_eq_zero_lem_248 i) j)
  simp only [matrix_linear_le_lem_12, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, k, mul_assoc,
    nonsing_inv_mul _ CombinatoricsGraphNs1064.P.det_eq_lem_170, mul_one, nonsing_inv_mul_cancel_left _ _ CombinatoricsGraphNs1064.P.det_eq_lem_170]
lemma det_eq_lem_336 (M : CoreArithmeticNs1920 D.n ℂ) (x y : IsPolynomialRingsEqPred490 D.n ℝ) : D.detDef_26 (matrix_linear_le_lem_12 D (E D y) * matrix_linear_le_lem_12 D M) x = star (D.detDef_26 (matrix_linear_le_lem_12 D (E D x) * M) y) := by
  have d : ∀ M, (matrix_linear_le_lem_12 D M).det = star M.det := fun M => by
    rw [matrix_linear_le_lem_12, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ CombinatoricsGraphNs1064.P.det_eq_lem_170, mul_one, det_conjTranspose]
  rw [CombinatoricsGraphNs1064.P.det_norm_eq_lem_22, CombinatoricsGraphNs1064.P.det_norm_eq_lem_22, ← d]
  simp only [computable_eq_lem_48, sub_eq_add_neg, CombinatoricsGraphNs1064.P.integral_lt_lem_6, CombinatoricsGraphNs1064.P.zmod_eq_lem_358, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_4198, CombinatoricsGraphNs1064.P.polynomial_rings_lt_lem_178, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_25490, mul_assoc, core_arithmetic_eq_lem_14624]
lemma core_arithmetic_eq_lem_14928 (y : IsPolynomialRingsEqPred490 D.n ℝ) : tensorKronecker D y = matrix_linear_le_lem_12 D (E D y) := (CombinatoricsGraphNs1064.P.det_norm_eq_lem_4 _).symm
lemma core_arithmetic_mem_lem_782 (x y : IsPolynomialRingsEqPred490 D.n ℝ) : D.detDef_26 (tensorKronecker D y) x = star (D.detDef_26 (tensorKronecker D x) y) := by
  simpa only [CombinatoricsGraphNs1064.P.polynomial_rings_lt_lem_178, mul_one, core_arithmetic_eq_lem_14928] using det_eq_lem_336 1 x y
lemma core_arithmetic_mem_lem_210 (a : CoreArithmeticNs1730 D g) (hx : x ∈ D.X) (M : CoreArithmeticNs1920 D.n ℂ) : D.detDef_26 (M * g.map ofReal) x = D.detDef_26 M (g *ᵥ x) * IsCardProdExistsPred12 D g x :=
  CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_25450 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 hx (det_eq_lem_268 a.1) (combinatorics_graph_eq_lem_684 a hx) M
lemma core_arithmetic_eq_lem_17360 (a : CoreArithmeticNs1730 D g) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    D.detDef_26 (tensorKronecker D (g *ᵥ y)) (g *ᵥ x) * IsCardProdExistsPred12 D g x * star (IsCardProdExistsPred12 D g y) = D.detDef_26 (tensorKronecker D y) x := by
  have e : matrix_linear_le_lem_12 D (g.map ofReal) * g.map ofReal = 1 := by
    rw [matrix_linear_le_lem_12, show (g.map ofReal)ᴴ = (g.map ofReal)ᵀ from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
      N.CoreArithmeticNs322.core_arithmetic_mem_lem_822 (det_eq_lem_268 a.1), nonsing_inv_mul _ CombinatoricsGraphNs1064.P.det_eq_lem_170]
  rw [← mul_one (tensorKronecker D y), ← e, ← mul_assoc, core_arithmetic_mem_lem_210 a hx, core_arithmetic_eq_lem_14928 y, det_eq_lem_336, core_arithmetic_mem_lem_210 a hy, ← core_arithmetic_eq_lem_14928, star_mul', ← core_arithmetic_mem_lem_782, mul_right_comm]
lemma norm_mem_lem_10 (cn : IsDiffAbsExistsPred) (hx : x ∈ D.X) : D.detDef_26 (tensorKronecker D D.y₀) x = 1 := by
  rw [tensorKronecker, CombinatoricsGraphNs1064.Y.mvpoly_poly_supp_eq_zero_lem_18, star_zero, neg_zero, CombinatoricsGraphNs1064.Y.core_arithmetic_eq_lem_1408, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn hx]
lemma matrix_norm_eq_lem_10 (a : CoreArithmeticNs1730 D g) (hx : x ∈ D.X) : ‖IsCardProdExistsPred12 D g x‖ ^ 2 * matrixMatrixDef_4 D (g *ᵥ x) = matrixMatrixDef_4 D x := by
  rw [CombinatoricsGraphNs1064.matrixMatrixDef_4, CombinatoricsGraphNs1064.matrixMatrixDef_4, ← core_arithmetic_eq_lem_17360 a hx hx, norm_mul, norm_mul, norm_star]; ring
open scoped Matrix.Norms.Operator in
lemma matrix_linear_eq_lem_11282 {n : ℕ} {M : CoreArithmeticNs1920 n ℂ} {v : IsPolynomialRingsEqPred490 n ℂ} {a : ℂ} (h : M *ᵥ v = a • v) : NormedSpace.exp M *ᵥ v = exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Complex.exp_eq_exp_ℂ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

end PureShimura.CoreArithmeticNs3740.A
