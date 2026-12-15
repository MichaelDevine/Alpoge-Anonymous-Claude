import Mathlib
import Proofs.MatrixLinear.BinaryPolynomialCoreArithmeticNs226
import Proofs.MatrixLinear.BinaryPolynomialMatrixLinearEqPart4
set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial
open Matrix

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {R : Type} [Field R] [CharZero R]

theorem matrix_linear_eq_lem_5518 (x : IsPolynomialRingsEqPred490 n R) : ad L R (-x) = -ad L R x := by
  simp only [ad, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem matrix_linear_eq_lem_10396 (y a b : IsPolynomialRingsEqPred490 n R) : ad L R y *ᵥ (ad L R a *ᵥ b) =
    ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b := by
  rw [sum_eq_lem_1198, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

theorem matrix_linear_eq_lem_13040 (y : IsPolynomialRingsEqPred490 n R) (p q : IsPolynomialRingsEqPred490 n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R y *ᵥ (ad L R y *ᵥ (ad L R p *ᵥ q)) =
      (-2 : R) • (ad L R p *ᵥ q) + (2 : R) • (ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q)) := by
  have d : ∀ a b, ad L R y *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b :=
    fun a b => matrix_linear_eq_lem_10396 L y a b
  rw [d p q, Matrix.mulVec_add, d p (ad L R y *ᵥ q), d (ad L R y *ᵥ p) q, hp, hq, matrix_linear_eq_lem_5518, Matrix.neg_mulVec,
    Matrix.mulVec_neg]
  module

theorem matrix_linear_eq_lem_10790 (y : IsPolynomialRingsEqPred490 n R) (h3 : ad L R y ^ 3 = -ad L R y) (p q : IsPolynomialRingsEqPred490 n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q) = ad L R p *ᵥ q := by
  set A := ad L R y with hA
  set w := ad L R p *ᵥ q with hw
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => matrix_linear_eq_lem_10396 L y a b
  have h1 : A *ᵥ w = ad L R p *ᵥ (A *ᵥ q) + ad L R (A *ᵥ p) *ᵥ q := d p q
  have h2 : A *ᵥ (A *ᵥ w) = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by
    rw [h1, Matrix.mulVec_add, d p (A *ᵥ q), d (A *ᵥ p) q, hp, hq, matrix_linear_eq_lem_5518, Matrix.neg_mulVec, Matrix.mulVec_neg]
    module
  have h_eq_hyp_9622 : A *ᵥ (A *ᵥ (A *ᵥ w)) = -(A *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have h4 : A *ᵥ (A *ᵥ (A *ᵥ w)) = (-4 : R) • (A *ᵥ w) := by
    rw [h2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, d (A *ᵥ p) (A *ᵥ q), hp, hq, matrix_linear_eq_lem_5518,
      Matrix.neg_mulVec, Matrix.mulVec_neg, h1]
    module
  have h5 : A *ᵥ w = 0 := by
    have : (3 : R) • (A *ᵥ w) = 0 := by
      have e := h_eq_hyp_9622.symm.trans h4
      calc (3 : R) • (A *ᵥ w) = -(A *ᵥ w) - (-4 : R) • (A *ᵥ w) := by module
        _ = 0 := by rw [e, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have core_arithmetic_eq_lem_23628 : A *ᵥ (A *ᵥ w) = 0 := by rw [h5, Matrix.mulVec_zero]
  rw [core_arithmetic_eq_lem_23628] at h2
  have : (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q) - w) = 0 := by
    rw [smul_sub]
    calc (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) - (2 : R) • w = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by module
      _ = 0 := h2.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (by norm_num))

theorem matrix_linear_eq_lem_9786 (y : IsPolynomialRingsEqPred490 n R) (h3 : ad L R y ^ 3 = -ad L R y) (u v : IsPolynomialRingsEqPred490 n R) :
    (1 + (2 : R) • ad L R y ^ 2) *ᵥ (ad L R u *ᵥ v) =
      ad L R ((1 + (2 : R) • ad L R y ^ 2) *ᵥ u) *ᵥ ((1 + (2 : R) • ad L R y ^ 2) *ᵥ v) := by
  set A := ad L R y with hA
  have mvpolyPolyDef_720 : ∀ x, (1 + (2 : R) • A ^ 2) *ᵥ x = x + (2 : R) • (A *ᵥ (A *ᵥ x)) := by
    intro x
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
  have a3 : ∀ x, A *ᵥ (A *ᵥ (A *ᵥ x)) = -(A *ᵥ x) := by
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => matrix_linear_eq_lem_10396 L y a b
  set u0 := u + A *ᵥ (A *ᵥ u)
  set u1 := -(A *ᵥ (A *ᵥ u))
  set v0 := v + A *ᵥ (A *ᵥ v)
  set v1 := -(A *ᵥ (A *ᵥ v))
  have hu : u = u0 + u1 := by simp [u0, u1]
  have core_arithmetic_eq_lem_15176 : v = v0 + v1 := by simp [v0, v1]
  have hu0 : A *ᵥ u0 = 0 := by simp only [u0, Matrix.mulVec_add, a3, add_neg_cancel]
  have abs_sum_le_lem_246 : A *ᵥ v0 = 0 := by simp only [v0, Matrix.mulVec_add, a3, add_neg_cancel]
  have hu1 : A *ᵥ (A *ᵥ u1) = -u1 := by simp only [u1, Matrix.mulVec_neg, a3, neg_neg]
  have hv1 : A *ᵥ (A *ᵥ v1) = -v1 := by simp only [v1, Matrix.mulVec_neg, a3, neg_neg]
  have core_arithmetic_eq_lem_19620 : (1 + (2 : R) • A ^ 2) *ᵥ u = u0 - u1 := by rw [mvpolyPolyDef_720]; simp only [u0, u1]; module
  have absMeasurableDef : (1 + (2 : R) • A ^ 2) *ᵥ v = v0 - v1 := by rw [mvpolyPolyDef_720]; simp only [v0, v1]; module
  have k := matrix_linear_eq_lem_10790 L y h3 u1 v1 hu1 hv1
  have z0 : ad L R (0 : IsPolynomialRingsEqPred490 n R) = 0 := by simp [ad]
  have matrix_linear_eq_lem_8896 : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v0)) = 0 := by rw [d u0 v0, hu0, abs_sum_le_lem_246, z0, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero]
  have h_eq_hyp_6922 : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v1)) = -(ad L R u0 *ᵥ v1) := by
    rw [d u0 v1, hu0, z0, Matrix.zero_mulVec, add_zero, d u0 (A *ᵥ v1), hu0, z0, Matrix.zero_mulVec, add_zero, hv1,
      Matrix.mulVec_neg]
  have artin_galois_ne_zero_lem_828 : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v0)) = -(ad L R u1 *ᵥ v0) := by
    rw [d u1 v0, abs_sum_le_lem_246, Matrix.mulVec_zero, zero_add, d (A *ᵥ u1) v0, abs_sum_le_lem_246, Matrix.mulVec_zero, zero_add, hu1, matrix_linear_eq_lem_5518,
      Matrix.neg_mulVec]
  have h_eq_hyp_3380 : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v1)) = 0 := by
    have e := matrix_linear_eq_lem_13040 L y u1 v1 hu1 hv1
    rw [k] at e
    rw [e]
    module
  have h_step_hyp_47926 : ∀ a b c e : IsPolynomialRingsEqPred490 n R, ad L R (a + b) *ᵥ (c + e) =
      ad L R a *ᵥ c + ad L R a *ᵥ e + ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [matrix_linear_eq_lem_11692, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
    abel
  have hbs : ∀ a b c e : IsPolynomialRingsEqPred490 n R, ad L R (a - b) *ᵥ (c - e) =
      ad L R a *ᵥ c - ad L R a *ᵥ e - ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [sub_eq_add_neg, sub_eq_add_neg, h_step_hyp_47926, matrix_linear_eq_lem_5518, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_neg]
    abel
  have L1 : ad L R u *ᵥ v = ad L R u0 *ᵥ v0 + ad L R u0 *ᵥ v1 + ad L R u1 *ᵥ v0 + ad L R u1 *ᵥ v1 := by
    rw [← h_step_hyp_47926, ← hu, ← core_arithmetic_eq_lem_15176]
  rw [core_arithmetic_eq_lem_19620, absMeasurableDef, hbs, mvpolyPolyDef_720, L1]
  simp only [Matrix.mulVec_add]
  rw [matrix_linear_eq_lem_8896, h_eq_hyp_6922, artin_galois_ne_zero_lem_828, h_eq_hyp_3380]
  module
end

theorem matrix_linear_eq_zero_lem_974 {n : ℕ} (X U CombinatoricsGraphNs270 IsComplexAnalyticMemPred2 : CoreArithmeticNs1920 n ℂ) (h_le_hyp_10292 : X * U = U * X) (h_step_hyp_30444 : X * CombinatoricsGraphNs270 = CombinatoricsGraphNs270 * X) (h_step_hyp_31472 : U * IsComplexAnalyticMemPred2 = IsComplexAnalyticMemPred2 * U) :
    ((X * IsComplexAnalyticMemPred2 - IsComplexAnalyticMemPred2 * X) * (U * CombinatoricsGraphNs270 - CombinatoricsGraphNs270 * U)).trace = 0 := by
  have e1 : (X * IsComplexAnalyticMemPred2 * CombinatoricsGraphNs270 * U).trace = (X * IsComplexAnalyticMemPred2 * U * CombinatoricsGraphNs270).trace := by
    rw [Matrix.trace_mul_comm (X * IsComplexAnalyticMemPred2 * CombinatoricsGraphNs270) U]
    rw [show U * (X * IsComplexAnalyticMemPred2 * CombinatoricsGraphNs270) = X * IsComplexAnalyticMemPred2 * U * CombinatoricsGraphNs270 by
      rw [← mul_assoc, ← mul_assoc, ← h_le_hyp_10292, mul_assoc X U IsComplexAnalyticMemPred2, h_step_hyp_31472, ← mul_assoc]]
  have e2 : (IsComplexAnalyticMemPred2 * X * CombinatoricsGraphNs270 * U).trace = (IsComplexAnalyticMemPred2 * X * U * CombinatoricsGraphNs270).trace := by
    rw [Matrix.trace_mul_comm (IsComplexAnalyticMemPred2 * X * CombinatoricsGraphNs270) U]
    rw [show U * (IsComplexAnalyticMemPred2 * X * CombinatoricsGraphNs270) = IsComplexAnalyticMemPred2 * X * U * CombinatoricsGraphNs270 by
      rw [← mul_assoc, ← mul_assoc, h_step_hyp_31472, mul_assoc IsComplexAnalyticMemPred2 U X, ← h_le_hyp_10292, ← mul_assoc]]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [e1, e2]
  ring

section
variable (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ)

theorem matrix_eq_lem_1568 (x : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℂ (mvpoly_poly_eq_lem_10 x) = (ad D.L ℝ x).map Complex.ofRealHom := by
  ext i j
  simp [ad, mvpoly_poly_eq_lem_10, Matrix.sum_apply]

theorem matrix_linear_mem_lem_1956 : matrix_linear_mem_lem_2370 D.L ℂ = (matrix_linear_mem_lem_2370 D.L ℝ).map Complex.ofRealHom := by
  ext i j
  simp [matrix_linear_mem_lem_2370]

theorem matrix_linear_mem_lem_258 (hy : y ∈ D.X) : ad D.L ℂ (mvpoly_poly_eq_lem_10 y) ^ 3 = -ad D.L ℂ (mvpoly_poly_eq_lem_10 y) := by
  obtain ⟨h3, -⟩ : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hy
  rw [matrix_eq_lem_1568, ← Matrix.map_pow, h3, Matrix.map_neg _ (map_neg Complex.ofRealHom)]

def matrixLinearDef_554 : CoreArithmeticNs1920 D.n ℂ := 1 + (2 : ℂ) • ad D.L ℂ (mvpoly_poly_eq_lem_10 y) ^ 2

def matrixLinearDef_484 (x : IsPolynomialRingsEqPred490 D.n ℂ) : IsPolynomialRingsEqPred490 D.n ℂ := -(matrixLinearDef_554 D y *ᵥ star x)

theorem matrix_lt_lem_118 : matrixLinearDef_554 D y = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2).map Complex.ofRealHom := by
  unfold matrixLinearDef_554
  rw [matrix_eq_lem_1568]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, pow_two, Matrix.mul_apply]

theorem matrix_linear_eq_lem_4182 (M : CoreArithmeticNs1920 D.n ℝ) (x : IsPolynomialRingsEqPred490 D.n ℂ) :
    star (M.map Complex.ofRealHom *ᵥ x) = M.map Complex.ofRealHom *ᵥ star x := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]

theorem matrix_eq_lem_244 (x z : IsPolynomialRingsEqPred490 D.n ℂ) : star (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (star x) *ᵥ star z := by
  ext k
  simp [Matrix.mulVec, dotProduct, matrix_sum_eq_lem_56, Pi.star_apply, star_sum, star_mul', Complex.star_def]

theorem matrix_linear_eq_lem_5730 (x : IsPolynomialRingsEqPred490 D.n ℂ) :
    matrixLinearDef_554 D y *ᵥ x = x + (2 : ℂ) • (ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ (ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ x)) := by
  unfold matrixLinearDef_554
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]

theorem matrix_linear_eq_lem_13670 (hy : y ∈ D.X) (x : IsPolynomialRingsEqPred490 D.n ℂ) :
    ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ (ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ (ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ x)) = -(ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) * ad D.L ℂ (mvpoly_poly_eq_lem_10 y) * ad D.L ℂ (mvpoly_poly_eq_lem_10 y) = ad D.L ℂ (mvpoly_poly_eq_lem_10 y) ^ 3 by rw [pow_succ, pow_two],
    matrix_linear_mem_lem_258 D y hy, Matrix.neg_mulVec]

theorem matrix_mem_lem_116 (hy : y ∈ D.X) (x : IsPolynomialRingsEqPred490 D.n ℂ) : matrixLinearDef_554 D y *ᵥ (matrixLinearDef_554 D y *ᵥ x) = x := by
  rw [matrix_linear_eq_lem_5730 D y x, matrix_linear_eq_lem_5730, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    matrix_linear_eq_lem_13670 D y hy (ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ x)]
  module

theorem matrix_mem_lem_248 (hy : y ∈ D.X) (x : IsPolynomialRingsEqPred490 D.n ℂ) : matrixLinearDef_484 D y (matrixLinearDef_484 D y x) = x := by
  unfold matrixLinearDef_484
  rw [star_neg, matrix_lt_lem_118, matrix_linear_eq_lem_4182, star_star, ← matrix_lt_lem_118, Matrix.mulVec_neg, neg_neg, matrix_mem_lem_116 D y hy]

theorem matrix_linear_eq_lem_13498 (hy : y ∈ D.X) (x z : IsPolynomialRingsEqPred490 D.n ℂ) :
    matrixLinearDef_484 D y (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (matrixLinearDef_484 D y z) *ᵥ matrixLinearDef_484 D y x := by
  unfold matrixLinearDef_484
  rw [matrix_eq_lem_244]
  unfold matrixLinearDef_554
  rw [matrix_linear_eq_lem_9786 D.L (mvpoly_poly_eq_lem_10 y) (matrix_linear_mem_lem_258 D y hy), matrix_linear_eq_lem_5518, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  conv_rhs => rw [matrix_eq_lem_594]

theorem matrix_linear_eq_lem_5386 (P : CoreArithmeticNs1920 D.n ℝ) (x : IsPolynomialRingsEqPred490 D.n ℂ) : (x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x).re =
    (fun i => (x i).re) ⬝ᵥ P *ᵥ (fun i => (x i).re) + (fun i => (x i).im) ⬝ᵥ P *ᵥ (fun i => (x i).im) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Pi.star_apply, Complex.star_def]
  try ring

theorem matrix_linear_ne_zero_lem_488 (hy : y ∈ D.X) (x : IsPolynomialRingsEqPred490 D.n ℂ) (hx : x ≠ 0) : x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ matrixLinearDef_484 D y x ≠ 0 := by
  obtain ⟨-, hpd⟩ : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hy
  set P := -(matrix_linear_mem_lem_2370 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) with hP
  have e : x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ matrixLinearDef_484 D y x = x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x := by
    unfold matrixLinearDef_484
    rw [matrix_lt_lem_118, matrix_linear_mem_lem_1956, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.map_mul, hP, Matrix.map_neg _ (map_neg Complex.ofRealHom),
      Matrix.neg_mulVec]
  rw [e]
  intro h0
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h0
  rw [matrix_linear_eq_lem_5386, Complex.zero_re] at core_arithmetic_eq_of_has_deriv_lem_2
  have q : ∀ v : IsPolynomialRingsEqPred490 D.n ℝ, 0 ≤ v ⬝ᵥ P *ᵥ v := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v = 0
    · simp [core_arithmetic_eq_lem_15176]
    · have := hpd.dotProduct_mulVec_pos core_arithmetic_eq_lem_15176
      rw [star_trivial] at this
      exact this.le
  have hab : (fun i => (x i).re) ≠ 0 ∨ (fun i => (x i).im) ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hx
    funext i
    exact Complex.ext (by simpa using congrFun hc.1 i) (by simpa using congrFun hc.2 i)
  rcases hab with ha | hb
  · have := hpd.dotProduct_mulVec_pos ha
    rw [star_trivial] at this
    linarith [q (fun i => (x i).im)]
  · have := hpd.dotProduct_mulVec_pos hb
    rw [star_trivial] at this
    linarith [q (fun i => (x i).re)]

theorem matrix_mem_lem_34 (x : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ mvpoly_poly_eq_lem_10 x = mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ x) := by
  ext k
  simp [mvpoly_poly_eq_lem_10, Matrix.mulVec, dotProduct, matrix_sum_eq_lem_56]

theorem submodule_abs_mem_lem_22 (V : MatrixLinearNs1520 D.n) : ∀ x ∈ matrixLinearDef_666 V, mvpoly_poly_eq_lem_10 x ∈ core_arithmetic_le_lem V := by
  intro x hx
  unfold matrixLinearDef_666 at hx
  induction hx using Submodule.span_induction with
  | mem w hw => obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := hw; exact Submodule.subset_span ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  | zero => rw [show mvpoly_poly_eq_lem_10 (0 : IsPolynomialRingsEqPred490 D.n ℝ) = 0 by ext; simp [mvpoly_poly_eq_lem_10]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [show mvpoly_poly_eq_lem_10 (a + b) = mvpoly_poly_eq_lem_10 a + mvpoly_poly_eq_lem_10 b by ext; simp [mvpoly_poly_eq_lem_10]]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [show mvpoly_poly_eq_lem_10 (r • a) = (r : ℂ) • mvpoly_poly_eq_lem_10 a by ext; simp [mvpoly_poly_eq_lem_10]]; exact Submodule.smul_mem _ _ ha

theorem matrix_linear_mem_lem_1256 (hy : y ∈ D.X) (V : MatrixLinearNs1520 D.n) (hV : ∀ x ∈ matrixLinearDef_666 V, ad D.L ℝ y *ᵥ x ∈ matrixLinearDef_666 V) :
    ∀ w ∈ core_arithmetic_le_lem V, matrixLinearDef_484 D y w ∈ core_arithmetic_le_lem V := by
  have hA : ∀ w ∈ core_arithmetic_le_lem V, ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ w ∈ core_arithmetic_le_lem V := by
    intro w hw
    unfold core_arithmetic_le_lem at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := hw
      rw [matrix_mem_lem_34]
      exact submodule_abs_mem_lem_22 D V _ (hV _ (Submodule.subset_span ⟨v, core_arithmetic_eq_lem_15176, rfl⟩))
    | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c ha
  have hs : ∀ w ∈ core_arithmetic_le_lem V, star w ∈ core_arithmetic_le_lem V := by
    intro w hw
    unfold core_arithmetic_le_lem at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := hw
      rw [show star (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v)) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v) by ext; simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]]
      exact Submodule.subset_span ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [star_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [star_smul]; exact Submodule.smul_mem _ _ ha
  intro w hw
  unfold matrixLinearDef_484
  rw [matrix_linear_eq_lem_5730]
  exact Submodule.neg_mem _ (Submodule.add_mem _ (hs w hw) (Submodule.smul_mem _ _ (hA _ (hA _ (hs w hw)))))

theorem submodule_abs_exists_lem_82 (V : MatrixLinearNs1520 D.n) (hp : V ≤ D.deriv_sum_eq_of_coeff_lem V) :
    core_arithmetic_le_lem V ≤ Submodule.span ℂ {z | ∃ b ∈ core_arithmetic_le_lem V, ∃ b' ∈ core_arithmetic_le_lem V, z = ad D.L ℂ b *ᵥ b'} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  have h := hp core_arithmetic_eq_lem_15176
  clear core_arithmetic_eq_lem_15176
  unfold PolynomialRingsNs280.deriv_sum_eq_of_coeff_lem at h
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩, _, Submodule.subset_span ⟨x', hx', rfl⟩,
      (matrix_linear_eq_lem_2048 D.L x x').symm⟩
  | zero =>
    show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D.n ℚ)) ∈ _
    rw [show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D.n ℚ)) = 0 by ext; simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (a + b)) ∈ _
    rw [show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (a + b)) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a) + mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 b) by ext; simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]]; exact Submodule.add_mem _ ha hb
  | smul q a _ ha =>
    show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (q • a)) ∈ _
    rw [show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (q • a)) = (q : ℂ) • mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a) by ext; simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]]; exact Submodule.smul_mem _ _ ha
end

theorem matrix_linear_eq_zero_lem_798 : IsMatrixLinearLePred114 := by
  intro D y hy V hsub hst h_step_hyp_35818 _ I hI coreArithmeticDef_2274 hab
  have z0 : ad D.L ℂ (0 : IsPolynomialRingsEqPred490 D.n ℂ) = 0 := by simp [ad]
  have val_fld_2636 := matrix_linear_mem_lem_1256 D y hy V hst
  have h_mem_hyp_4280 : ∀ c ∈ core_arithmetic_le_lem V, ∀ b ∈ I, ad D.L ℂ c *ᵥ b ∈ I := fun c hc b hb => coreArithmeticDef_2274 c hc b hb
  have matrixLinearDef_184 : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0 := fun a ha b hb => hab a ha b hb
  have pos : ∀ x, x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ matrixLinearDef_484 D y x = 0 → x = 0 := fun x h => by
    by_contra hx
    exact matrix_linear_ne_zero_lem_488 D y hy x hx h
  have comm : ∀ a b : IsPolynomialRingsEqPred490 D.n ℂ, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a := by
    intro a b h
    have := congrArg (ad D.L ℂ) h
    rw [sum_eq_lem_1198, z0] at this
    exact sub_eq_zero.mp this
  have s1 : ∀ a ∈ I, ad D.L ℂ a *ᵥ matrixLinearDef_484 D y a = 0 := by
    intro a ha
    have hz : ad D.L ℂ a *ᵥ matrixLinearDef_484 D y a ∈ I := by
      rw [matrix_eq_lem_594]
      exact I.neg_mem (h_mem_hyp_4280 _ (val_fld_2636 a (hI ha)) a ha)
    have h_step_hyp_49348 : matrixLinearDef_484 D y (ad D.L ℂ a *ᵥ matrixLinearDef_484 D y a) = ad D.L ℂ a *ᵥ matrixLinearDef_484 D y a := by
      rw [matrix_linear_eq_lem_13498 D y hy, matrix_mem_lem_248 D y hy]
    apply pos
    rw [h_step_hyp_49348, matrix_eq_lem_196, matrixLinearDef_184 _ hz a ha]
    simp
  have s2 : ∀ a ∈ I, ∀ b ∈ core_arithmetic_le_lem V, ad D.L ℂ b *ᵥ a = 0 := by
    intro a ha b hb
    have hu : ad D.L ℂ b *ᵥ a ∈ I := h_mem_hyp_4280 b hb a ha
    generalize hu' : ad D.L ℂ b *ᵥ a = u at hu
    have hW : ad D.L ℂ a *ᵥ matrixLinearDef_484 D y u = 0 := by
      apply pos
      rw [matrix_linear_eq_lem_13498 D y hy a (matrixLinearDef_484 D y u), matrix_mem_lem_248 D y hy u, matrix_linear_eq_lem_10168, sum_eq_lem_1198, sum_eq_lem_1198]
      exact matrix_linear_eq_zero_lem_974 _ _ _ _ (comm _ _ (matrixLinearDef_184 a ha _ hu)) (comm _ _ (s1 a ha)) (comm _ _ (s1 _ hu))
    apply pos
    rw [← hu', ← matrix_eq_lem_196, hu', hW]
    simp
  have witt_subspace_eq_lem_2272 : ∀ a ∈ I, a = 0 := by
    intro a ha
    have hc : ∀ b' ∈ core_arithmetic_le_lem V, ad D.L ℂ b' *ᵥ matrixLinearDef_484 D y a = 0 := by
      intro b' hb'
      have h1 : matrixLinearDef_484 D y (ad D.L ℂ b' *ᵥ matrixLinearDef_484 D y a) = 0 := by
        rw [matrix_linear_eq_lem_13498 D y hy, matrix_mem_lem_248 D y hy, matrix_eq_lem_594, s2 a ha _ (val_fld_2636 b' hb'), neg_zero]
      have := congrArg (matrixLinearDef_484 D y) h1
      rwa [matrix_mem_lem_248 D y hy, show matrixLinearDef_484 D y 0 = 0 by simp [matrixLinearDef_484]] at this
    have key : ∀ w ∈ Submodule.span ℂ {z | ∃ b ∈ core_arithmetic_le_lem V, ∃ b' ∈ core_arithmetic_le_lem V, z = ad D.L ℂ b *ᵥ b'},
        w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ matrixLinearDef_484 D y a = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨b, hb, b', hb', rfl⟩ := hw
        rw [← matrix_eq_lem_196, hc b' hb']
        simp
      | zero => simp
      | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [add_dotProduct, hu, core_arithmetic_eq_lem_15176, add_zero]
      | smul c u _ hu => rw [smul_dotProduct, hu, smul_zero]
    exact pos a (key a (submodule_abs_exists_lem_82 D V h_step_hyp_35818 (hI ha)))
  rw [eq_bot_iff]
  intro a ha
  exact (Submodule.mem_bot ℂ).mpr (witt_subspace_eq_lem_2272 a ha)

theorem matrix_linear_eq_lem_4164 (hz : IsSubmoduleAbsExistsPred34) (he : IsMatrixLinearExistsPred328) : IsCompactCardNormExistsPred := matrix_linear_eq_lem_1306 hz he matrix_linear_eq_zero_lem_798

end PureShimura.BinaryPolynomial
