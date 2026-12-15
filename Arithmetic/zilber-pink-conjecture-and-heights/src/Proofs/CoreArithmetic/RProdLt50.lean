import Proofs.ComplexAnalytic.RMatrixEq710

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (IsCoreArithmeticEqPred2272 norm_mem_lem card_eq_lem_12 norm_lt_lem_84 mvpoly_poly_coeff_le_lem_62 det_eq_lem_358 matrix_linear_le_lem_12 E core_arithmetic_eq_lem_4392 computable_eq_lem_48)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x x' y v : IsPolynomialRingsEqPred490 D.n ℝ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ}

theorem prod_lt_lem_50 (M : CoreArithmeticNs1920 D.n ℂ) : matrix_linear_mem_lem_2370 D.L ℂ * matrix_linear_le_lem_12 D M = Mᴴ * matrix_linear_mem_lem_2370 D.L ℂ := mul_nonsing_inv_cancel_left _ _ CombinatoricsGraphNs1064.P.det_eq_lem_170
theorem prod_eq_lem_372 {b : IsPolynomialRingsEqPred490 D.n ℝ} (h : b ∈ Lie.core_arithmetic_mem_lem_4 D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c : Fin s → IsPolynomialRingsEqPred490 D.n ℝ} (f : Lie.ArtinGaloisNs1316 D.L D.y₀ b t c)
    (q : ∀ a, 0 < 1 - t a ^ 2) : matrixMatrixDef_4 D (Lie.MatrixLinearNs1182 D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := CombinatoricsGraphNs1064.P.matrixDef_10 (D := D)
  have e := core_arithmetic_eq_lem_22986 _ D.L _ D.mem b h s t c f B hB
  have a := det_eq_lem_358 hB (matrix_linear_le_lem_12 D (Lie.matrixDef_140 D.L (Lie.IsMvpolyPolyMvpolyLePred2 D.L D.y₀ b)) * Lie.matrixDef_140 D.L (Lie.IsMvpolyPolyMvpolyLePred2 D.L D.y₀ b))
  rw [Matrix.mul_assoc (matrix_linear_le_lem_12 _ _), ← Matrix.mul_assoc _ (matrix_linear_le_lem_12 _ _), Matrix.mul_assoc _ _ (matrix_linear_le_lem_12 _ _), prod_lt_lem_50,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [core_arithmetic_eq_lem_4392, E, ((submodule_eq_lem_448 D _ mvpoly_poly_coeff_le_lem_62).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (MatrixLinearNs642.MatrixLinearNs2792.matrixMatrixDef_4 hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem abs_sum_prod_mem_lem_8 {ι κ : Type} [Fintype κ] [DecidableEq κ] (e : ι → Matrix κ κ ℝ) (u : ι → ℝ) (h1 : ∀ a, e a * e a = e a)
    (h2 : ∀ a b, a ≠ b → e a * e b = 0) (s : Finset ι) : (1 - ∑ a ∈ s, u a • e a).det = ∏ a ∈ s, (1 - u a) ^ (e a).trace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have z : e a * ∑ b ∈ s, u b • e b = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b hb => by rw [mul_smul_comm, h2 a b (ne_of_mem_of_not_mem hb ha).symm, smul_zero]
    have i : matrixMatrixDef_14 (e a) * matrixMatrixDef_14 (e a) = matrixMatrixDef_14 (e a) := by rw [← map_mul, h1]
    have t : (e a).trace = (matrixMatrixDef_14 (e a)).rank := ofReal_injective (by
      rw [ofReal_natCast, ← MatrixLinearNs642.MatrixLinearNs2792.matrix_linear_eq_of_matrix_lem_750 i]; exact AddMonoidHom.map_trace ofRealHom _)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, t, Real.rpow_natCast,
      show 1 - (u a • e a + ∑ b ∈ s, u b • e b) = (1 - u a • e a) * (1 - ∑ b ∈ s, u b • e b) by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -u a • z, det_mul]
    congr 1
    refine ofReal_injective ((ofRealHom.map_det _).trans ?_)
    push_cast
    rw [← det_eq_of_matrix_lem_68 i, map_sub, map_one]
    exact congrArg (fun M : Matrix κ κ ℂ => (1 - M).det) (Matrix.ext fun i j => ofReal_mul _ _)
theorem matrix_det_eq_lem_348 (hy : y ∈ D.X) (p : v ∈ D.pp y) : euclid_norm_eq_lem_8 D y v = v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v := by
  rw [euclid_norm_eq_lem_8, show D.exp_norm_exists_lem_6 y = -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y) from rfl, neg_mulVec, ← mulVec_mulVec, (matrix_linear_iff_lem_1196 (matrix_linear_mem_lem_2604 hy)).1 p, mulVec_neg, neg_neg]
theorem diff_det_eq_of_matrix_lem_6 {κ : Type} [Fintype κ] [DecidableEq κ] {A : IsPolynomialRingsEqPred490 D.n ℝ → Matrix κ κ ℂ} (a : ∀ i j, D.ComplexAnalyticNs154 fun x => A x i j) :
    D.ComplexAnalyticNs154 fun x => (A x).det := by
  simp only [det_apply']
  exact AbelianHeightsNs16.artin_galois_lt_of_sum_lem (R := AbelianHeightsNs16.artin_galois_prop_lem_1672 D) fun σ _ => mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ (AbelianHeightsNs16.card_prod_ne_zero_lem_2 fun i _ => a _ _)
theorem core_arithmetic_lt_lem_364 (M : CoreArithmeticNs1920 D.n ℂ) : D.ComplexAnalyticNs154 (D.detDef_26 M) :=
  (AbelianHeightsNs16.matrix_linear_eq_lem_3836 (AbelianHeightsNs16.matrix_linear_prop_lem_1014 matrix_linear_eq_lem_10916 submodule_eq_lem_448) (AbelianHeightsNs16.norm_exists_lem_134 matrix_linear_eq_lem_10916 submodule_eq_lem_448 (AbelianHeightsNs16.matrix_linear_prop_lem_1014 matrix_linear_eq_lem_10916 submodule_eq_lem_448)) D).1 M
theorem mvpolyPolySumDef (hy : y ∈ D.X) : 0 < matrixMatrixDef_4 D y := norm_lt_lem_84 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 hy

variable (h : ConvexMeasureNs1758 D l r τ B q)
include h
theorem norm_sum_le_lem (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (b : artin_galois_iff_lem_86 l *ᵥ v = v) (p : v ∈ D.pp y) :
    contDef_18 r v * artinGaloisDef_132 (τ y) = -(artinGaloisDef_132 (τ y) * contDef_18 r v) ∧ contDef_18 r (ad D.L ℝ y *ᵥ v) = artinGaloisDef_132 (τ y) * contDef_18 r v := by
  have e1 := matrix_linear_eq_lem_2952 h hy b
  have e2 := matrix_linear_eq_lem_2952 h hy (complex_analytic_mem_lem_142 h hy.2 b)
  have j := ((matrix_linear_eq_lem_7998 g).1 _ (sumDef_8 h hy)).1
  rw [matrix_linear_eq_lem_10982 hy.1 p, map_neg] at e2
  generalize artinGaloisDef_132 (τ y) = J, contDef_18 r v = A, contDef_18 r (ad D.L ℝ y *ᵥ v) = R at e1 e2 j
  have a : J * A * J = A := by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (j * A + A * j - (J * e1 - e1 * J + (2 : ℝ) • e2))
  have c : A * J = -(J * A) := by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) j * A * J - J * a
  exact ⟨c, by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (-2⁻¹ : ℝ) • (e1 + c)⟩
theorem det_norm_le_lem (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * ‖D.detDef_26 (tensorKronecker D y) x‖ ^ 2 = matrixMatrixDef_4 D y * matrixMatrixDef_4 D x ∧
    ‖(τ x - IsPolynomialRingsExistsPred102 (τ y)).det‖ ^ 2 * ρ ^ (2 * q : ℝ) = 4 ^ g * (((τ y).map im).det * ((τ x).map im).det) := by
  obtain ⟨b, m, e, artin_galois_le_lem_2990⟩ := val_exists_lem hy.1 hx.1
  have s1 : Lie.Sub D.L (LinearMap.eqLocus (artin_galois_iff_lem_86 l).mulVecLin LinearMap.id) := fun u a v b => complex_analytic_mem_lem_142 h a b
  have fb : artin_galois_iff_lem_86 l *ᵥ b = b := (((matrix_linear_eq_lem_10916 _ D.L y (matrix_linear_mem_lem_2604 hy.1)).2.2.2.2.2.2 b m).2.2 _ s1 (s1 y hy.2)).1 (e ▸ sub_mem hx.2 hy.2)
  obtain ⟨s, t, c, f, ht, linear_recurrence_eq_zero_of_submodule_matrix_lem_4⟩ := core_arithmetic_eq_lem_10876 _ D.L y (matrix_linear_mem_lem_2604 hy.1) b m.1
  replace linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : ∀ a, artin_galois_iff_lem_86 l *ᵥ c a = c a := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 _ s1 (s1 y hy.2) fb
  have pc : ∀ a, c a ∈ D.pp y := fun a => (submodule_eq_lem_448 D y hy.1).2.1.le (f.pos a).2.2.1
  have t1 : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 m i) two_ne_zero)
  have linear_recurrence_eq_lem_476 : ∀ a, 0 ≤ c a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ c a := fun a =>
    matrix_det_eq_lem_348 hy.1 (pc a) ▸ (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 hy.1)).posSemidef.dotProduct_mulVec_nonneg (c a)
  have matrixLinearDef_1292 := (congrArg (matrixMatrixDef_4 (IsCoreArithmeticEqPred2272 hy.1)) e).symm.trans (prod_eq_lem_372 (D := IsCoreArithmeticEqPred2272 hy.1) m f t1)
  have matrixLinearDef_936 := mvpolyPolySumDef (D := IsCoreArithmeticEqPred2272 hy.1) ((norm_mem_lem hy.1).ge hx.1)
  refine ⟨_, matrixLinearDef_936, matrixLinearDef_1292.trans_le (Finset.prod_le_one₀ (fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le) fun a _ =>
    Real.rpow_le_one (t1 a).le (sub_le_self _ (sq_nonneg _)) (linear_recurrence_eq_lem_476 a)), card_eq_lem_12 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 hy.1 hx.1, ?_⟩
  have j := ((matrix_linear_eq_lem_7998 g).1 _ (sumDef_8 h hy)).1
  have lie : ∀ u v, artin_galois_iff_lem_86 l *ᵥ u = u → artin_galois_iff_lem_86 l *ᵥ v = v → contDef_18 r (ad D.L ℝ u *ᵥ v) = contDef_18 r u * contDef_18 r v - contDef_18 r v * contDef_18 r u :=
    fun u v a b => (h.lie u v a b).2.symm
  have matrix_linear_eq_lem_6810 := fun a => (norm_sum_le_lem h hy (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a) (pc a)).1
  have r1 : ∀ a, contDef_18 r (ad D.L ℝ (c a) *ᵥ y) = contDef_18 r (c a) * artinGaloisDef_132 (τ y) := fun a => by
    rw [matrix_eq_lem_1910, map_neg, (norm_sum_le_lem h hy (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a) (pc a)).2, matrix_linear_eq_lem_6810]
  have matrix_linear_le_lem_2040 : ∀ a a', a ≠ a' → contDef_18 r (c a) * contDef_18 r (c a') = 0 := fun a a' d => by
    have linear_recurrence_eq_lem_486 := lie _ _ (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a')
    have linear_recurrence_eq_lem_500 := lie _ _ (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a) (complex_analytic_mem_lem_142 h (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a') hy.2)
    rw [show ad D.L ℝ _ *ᵥ _ = 0 from (f.matrix_linear_eq_lem_5210 a a' d).1, map_zero] at linear_recurrence_eq_lem_486
    rw [show ad D.L ℝ _ *ᵥ ad D.L ℝ _ *ᵥ y = 0 from (f.matrix_linear_eq_lem_5210 a a' d).2, map_zero, r1] at linear_recurrence_eq_lem_500
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (linear_recurrence_eq_lem_500 * artinGaloisDef_132 (τ y) - contDef_18 r (c a') * matrix_linear_eq_lem_6810 a * artinGaloisDef_132 (τ y) + linear_recurrence_eq_lem_486 * artinGaloisDef_132 (τ y) * artinGaloisDef_132 (τ y)) +
      contDef_18 r (c a) * contDef_18 r (c a') * j
  have polynomial_rings_le_lem_1078 : ∀ a, (4 : ℝ) • contDef_18 r (c a) ^ 3 = contDef_18 r (c a) := fun a => by
    have k := congrArg (contDef_18 r) (f.pos a).2.2.2
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, lie _ _ (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a) (complex_analytic_mem_lem_142 h (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a) (complex_analytic_mem_lem_142 h (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a) hy.2)),
      lie _ _ (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a) (complex_analytic_mem_lem_142 h (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a) hy.2), r1] at k
    have := matrix_linear_eq_lem_6810 a
    generalize artinGaloisDef_132 (τ y) = J, contDef_18 r (c a) = A at k j this
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * this) - A * this * A) * J
  obtain ⟨a1, a2⟩ := norm_sum_le_lem h hy fb ((submodule_eq_lem_448 D y hy.1).2.1.le m.1)
  have convexMeasureDef_96 : (1 + (2 : ℝ) • contDef_18 r b).det ^ 2 = (matrixMatrixDef_4 (IsCoreArithmeticEqPred2272 hy.1) x ^ (2 * q : ℝ)) ^ 2 := by
    have d0 : (artinGaloisDef_132 (τ y)).det ≠ 0 := left_ne_zero_of_mul (by rw [← det_mul, j, det_neg]; simp)
    have d1 : (1 + (2 : ℝ) • contDef_18 r b).det = (1 - (2 : ℝ) • contDef_18 r b).det := mul_left_cancel₀ d0 (by
      rw [mul_comm _ (det (1 - _)), ← det_mul, ← det_mul]
      exact congrArg det (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • a1))
    have d2 : contDef_18 r b * contDef_18 r b = ∑ a, t a ^ 2 • contDef_18 r (c a) ^ 2 := by
      rw [f.sum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => (Finset.sum_eq_single a (fun a' _ d => ?_) (by simp)).trans ?_ <;>
        simp only [map_smul, smul_mul_smul_comm, sq]
      rw [matrix_linear_le_lem_2040 _ _ d.symm, smul_zero]
    rw [sq, ← Real.rpow_mul_natCast matrixLinearDef_936.le, matrixLinearDef_1292, ← Real.finsetProd_rpow _ _ fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le]
    nth_rw 1 [d1]
    rw [← det_mul, show (1 - (2 : ℝ) • contDef_18 r b) * (1 + (2 : ℝ) • contDef_18 r b) = 1 - ∑ a, t a ^ 2 • (4 : ℝ) • contDef_18 r (c a) ^ 2 by
      simp only [smul_comm _ (4 : ℝ), ← Finset.smul_sum, ← d2]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module), abs_sum_prod_mem_lem_8 _ _ (fun a => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (polynomial_rings_le_lem_1078 a * contDef_18 r (c a))) fun a a' d => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (16 : ℝ) • (contDef_18 r (c a) * matrix_linear_le_lem_2040 a a' d * contDef_18 r (c a'))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Real.rpow_mul (t1 a).le, trace_smul, ← complex_analytic_eq_lem_734, (h.mvpoly_poly_tot_deg_le_lem_20 y hy _ (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 a)).1 (pc a), matrix_det_eq_lem_348 hy.1 (pc a), smul_eq_mul]
    congr 1
    push_cast
    ring
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := polynomial_rings_eq_lem_5700 h hx hy
  have sumDef_200 := (sumDef_8 h hy).2.det_pos
  have x0 := (sumDef_8 h hx).2.det_pos
  have v := convex_measure_eq_lem_7024 (M := 1 + (2 : ℝ) • contDef_18 r b) (Eq.trans (by
    rw [artin_galois_le_lem_2990, Lie.IsMvpolyPolyMvpolyLePred2, map_add (IsMatrixDetNeZeroPred8 r), map_smul, ← matrix_eq_lem_498, ← matrix_eq_lem_498, Lie.matrix_linear_le_of_matrix_lem_2, a2, ← neg_eq_iff_eq_neg.2 a1, map_add, map_one, complex_analytic_eq_lem_612,
      map_neg, map_mul]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, (norm_le_of_matrix_abs_lem_2 (sumDef_8 h hy)).2.1, Matrix.mul_smul, smul_neg,
      smul_smul, I_mul_I]
    module) abelianHeightsDef_260)
  have n := congrArg (fun M => ‖det M‖) complexAnalyticDef_38
  simp only [det_mul, norm_mul, matrix_eq_lem_364, norm_pow, norm_I, Complex.norm_ofNat, mul_one, norm_real, Real.norm_of_nonneg sumDef_200.le] at n
  rw [← (pow_left_inj₀ (nonneg_of_mul_nonneg_left (v ▸ by positivity) sumDef_200) (by positivity) two_ne_zero).1 convexMeasureDef_96,
    show (4 : ℝ) ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
  refine mul_right_cancel₀ sumDef_200.ne' ?_
  linear_combination ‖(τ x - IsPolynomialRingsExistsPred102 (τ y)).det‖ ^ 2 * v +
    ((τ x).map im).det * (‖(τ x - IsPolynomialRingsExistsPred102 (τ y)).det‖ * ‖W.det‖ + 2 ^ g * ((τ y).map im).det) * n
theorem det_exists_lem_30 (k : ArtinGaloisStruct496) (σ : ArtinGaloisNs1088 g) : ∃ f, D.ComplexAnalyticNs154 f ∧ ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), (τ x - σ).det = f x := by
  choose f a b using artin_galois_prop_lem_1672 h k
  exact ⟨fun x => (of fun i j => f i j x - σ i j).det, diff_det_eq_of_matrix_lem_6 fun i j => sub_mem (S := Subring _) (H := AbelianHeightsNs16.artin_galois_prop_lem_1672 D) (a i j)
    ⟨_, differentiableOn_const (σ i j), fun _ _ => rfl⟩, fun x hx => congrArg det (Matrix.ext fun i j => congrArg (· - _) (b i j x hx))⟩
omit h in
theorem abs_eq_lem_212 (k : ArtinGaloisStruct496) : IsAnalyticEqPred := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (AbelianHeightsNs16.artin_galois_prop_lem_1672 D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := det_exists_lem_30 h k (IsPolynomialRingsExistsPred102 (τ y))
  have linear_recurrence_eq_lem_476 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(matrixMatrixDef_4 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.detDef_26 (tensorKronecker D y) x ^ p,
    CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_2016 ((AbelianHeightsNs16.artin_galois_prop_lem_1672 D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((AbelianHeightsNs16.artin_galois_prop_lem_1672 D).pow_mem f1 b)) (core_arithmetic_lt_lem_364 _) linear_recurrence_eq_lem_476 p, fun x hx => ?_⟩
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, -, n1, polynomial_rings_not_lem_24⟩ := det_norm_le_lem h hx hy
  have sumDef_200 := (sumDef_8 h hy).2.det_pos
  have matrixLinearDef_936 := mvpolyPolySumDef hy.1
  have linear_recurrence_eq_lem_486 := norm_pos_iff.2 (linear_recurrence_eq_lem_476 x hx.1)
  replace polynomial_rings_not_lem_24 := congrArg (· ^ b) polynomial_rings_not_lem_24
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast IsCoreArithmeticExistsPred468.le, e, Real.rpow_natCast] at n1 polynomial_rings_not_lem_24
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.detDef_26 (tensorKronecker D y) x‖ ^ 2) ^ p * polynomial_rings_not_lem_24 - (‖(τ x - IsPolynomialRingsExistsPred102 (τ y)).det‖ ^ 2) ^ b * n1
variable (k : ArtinGaloisStruct496) {𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.ComplexAnalyticNs154 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ‖𝒥 y‖ ^ 2 * matrixMatrixDef_4 D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
theorem mvpoly_poly_matrix_exists_lem_12 (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : 𝒥 x ≠ 0 := fun z => by
  have := e x hx
  have x0 := (sumDef_8 h hx).2.det_pos
  rw [z, norm_zero, zero_pow two_ne_zero, zero_mul] at this
  exact absurd this (by positivity)
include k a
theorem matrix_linear_eq_of_mvpoly_poly_lem_274 (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) :
    𝒥 x * star (𝒥 y) * D.detDef_26 (tensorKronecker D y) x ^ p * ((2 * I) ^ g) ^ b = C * (τ x - IsPolynomialRingsExistsPred102 (τ y)).det ^ b := by
  obtain ⟨f, f1, f2⟩ := det_exists_lem_30 h k (IsPolynomialRingsExistsPred102 (τ y))
  have linear_recurrence_eq_lem_476 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  have sumDef_200 := (sumDef_8 h hy).2.det_pos
  have matrixLinearDef_936 := mvpolyPolySumDef hy.1
  have n : ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), 𝒥 x * D.detDef_26 (tensorKronecker D y) x ^ p ≠ 0 ∧ f x ^ b ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (x = y → ρ = 1) ∧
      ‖𝒥 x * D.detDef_26 (tensorKronecker D y) x ^ p / f x ^ b‖ ^ 2 = C * matrixMatrixDef_4 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b * ρ ^ (2 * q * b - p : ℝ) :=
    fun x hx => by
      obtain ⟨ρ, IsCoreArithmeticExistsPred468, h_step_hyp_18308, n1, polynomial_rings_not_lem_24⟩ := det_norm_le_lem h hx hy
      have d := det_ne_zero_lem_126 h hx hy
      refine ⟨mul_ne_zero (mvpoly_poly_matrix_exists_lem_12 h C0 e hx) (pow_ne_zero _ (linear_recurrence_eq_lem_476 x hx.1)), f2 x hx ▸ pow_ne_zero _ d, ρ, IsCoreArithmeticExistsPred468, h_step_hyp_18308, fun z => ?_, ?_⟩
      · rw [z, show ‖D.detDef_26 (tensorKronecker D y) y‖ = matrixMatrixDef_4 D y from rfl, sq] at n1
        exact (mul_eq_right₀ (mul_pos matrixLinearDef_936 matrixLinearDef_936).ne').1 n1
      replace polynomial_rings_not_lem_24 := congrArg (· ^ b) polynomial_rings_not_lem_24
      replace n1 := congrArg (· ^ p) n1
      have := norm_pos_iff.2 d
      simp only [mul_pow] at n1 polynomial_rings_not_lem_24
      rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, Real.rpow_sub IsCoreArithmeticExistsPred468, Real.rpow_mul_natCast IsCoreArithmeticExistsPred468.le, Real.rpow_natCast, mul_pow]
      field_simp
      linear_combination ‖𝒥 x‖ ^ 2 * (4 ^ g) ^ b * ((τ y).map im).det ^ b * n1 +
        matrixMatrixDef_4 D y ^ p * (4 ^ g) ^ b * ((τ y).map im).det ^ b * e x hx - C * matrixMatrixDef_4 D y ^ p * polynomial_rings_not_lem_24
  have a1 : D.ComplexAnalyticNs154 fun x => 𝒥 x * D.detDef_26 (tensorKronecker D y) x ^ p := (AbelianHeightsNs16.artin_galois_prop_lem_1672 D).mul_mem a ((AbelianHeightsNs16.artin_galois_prop_lem_1672 D).pow_mem (core_arithmetic_lt_lem_364 _) p)
  have a2 : D.ComplexAnalyticNs154 fun x => f x ^ b := (AbelianHeightsNs16.artin_galois_prop_lem_1672 D).pow_mem f1 b
  obtain ⟨core_arithmetic_le_lem_1694, y2, _, -, -, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := n y hy
  rw [h_val_hyp_172 rfl, Real.one_rpow] at IsWittSubspaceLtPred50
  have c : 𝒥 x * D.detDef_26 (tensorKronecker D y) x ^ p / f x ^ b = 𝒥 y * D.detDef_26 (tensorKronecker D y) y ^ p / f y ^ b := by
    obtain z | z := le_total 0 (2 * q * b - p : ℝ)
    · refine IsAbelianHeightsLePred24 h k hy a1 a2 (fun x hx => ?_) hx
      obtain ⟨-, core_arithmetic_le_lem_5742, ρ, IsCoreArithmeticExistsPred468, h_step_hyp_18308, -, core_arithmetic_le_lem_306⟩ := n x hx
      exact ⟨core_arithmetic_le_lem_5742, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (core_arithmetic_le_lem_306 ▸ IsWittSubspaceLtPred50 ▸
        mul_le_mul_of_nonneg_left (Real.rpow_le_one IsCoreArithmeticExistsPred468.le h_step_hyp_18308 z) (by positivity))⟩
    · rw [← inv_div, ← inv_div (f y ^ b)]
      refine congrArg Inv.inv (IsAbelianHeightsLePred24 h k hy a2 a1 (fun x hx => ?_) hx)
      obtain ⟨x1, -, ρ, IsCoreArithmeticExistsPred468, h_step_hyp_18308, -, core_arithmetic_le_lem_306⟩ := n x hx
      refine ⟨x1, ?_⟩
      rw [← inv_div, ← inv_div _ (f y ^ b), norm_inv, norm_inv]
      exact inv_anti₀ (norm_pos_iff.2 (div_ne_zero core_arithmetic_le_lem_1694 y2)) (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1
        (core_arithmetic_le_lem_306 ▸ IsWittSubspaceLtPred50 ▸ mul_le_mul_of_nonneg_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos IsCoreArithmeticExistsPred468 h_step_hyp_18308 z) (by positivity)))
  have mvpolyPolyMvpolyDef_202 := congrArg ofReal (e y hy)
  rw [div_eq_div_iff (n x hx).2.1 y2, ← f2 x hx, ← f2 y hy, matrix_eq_lem_364, (k D y hy.1).2.1, mul_pow] at c
  generalize ((τ y).map im).det = Y at c mvpolyPolyMvpolyDef_202 sumDef_200
  push_cast at mvpolyPolyMvpolyDef_202
  rw [← mul_conj', starRingEnd_apply] at mvpolyPolyMvpolyDef_202
  refine mul_right_cancel₀ (pow_ne_zero b (ofReal_ne_zero.2 sumDef_200.ne')) ?_
  linear_combination star (𝒥 y) * c + (τ x - IsPolynomialRingsExistsPred102 (τ y)).det ^ b * mvpolyPolyMvpolyDef_202

end PureShimura.CoreArithmeticNs3740.R
