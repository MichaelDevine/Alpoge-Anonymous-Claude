import Proofs.ComplexAnalytic.ComplexAnalyticNs144ComplexAnalyticNs176
import Proofs.ConvexMeasure.ConvexMeasureNs1628Lt294

set_option autoImplicit false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6.MatrixLinearNs984
open Matrix Complex Filter Topology Metric MatrixLinearNs642.B PureShimura.ComplexAnalyticNs6.WittSubspaceNs1056 PureShimura.ComplexAnalyticNs6.ConvexMeasureNs1628 PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs144 MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

lemma matrix_linear_eq_lem_10708 {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] W) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖f x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  let g := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ f)
  ⟨‖g‖ + 1, by positivity, fun x y => (g.le_opNorm₂ x y).trans (by gcongr; exact (lt_add_one _).le)⟩

lemma norm_le_lem_262 {n : ℕ} {Q : CoreArithmeticNs1920 n ℝ} (h : Q.PosDef) : ∃ s : ℝ, 0 < s ∧ ∀ x, s * ‖x‖ ^ 2 ≤ x ⬝ᵥ Q *ᵥ x := by
  obtain ⟨s, s0, hs⟩ := (MatrixLinearNs642.MatrixLinearNs2296.cone_2 (X := ℝ) (V := IsPolynomialRingsEqPred490 n ℝ) (E := {q | q.2 ⬝ᵥ Q *ᵥ q.2 ≤ q.1 * ‖q.2‖ ^ 2})
    (isClosed_le (continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)) (by fun_prop))
    (fun x v s h => by
      change (s • v) ⬝ᵥ _ *ᵥ (s • v) ≤ x * ‖s • v‖ ^ 2
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, mul_left_comm, pow_two s]
      exact mul_le_mul_of_nonneg_left h (mul_self_nonneg _)) (x₀ := 0)
    fun u k => by_contra fun u0 => (h.dotProduct_mulVec_pos u0).not_ge (le_of_le_of_eq k (zero_mul _))).exists_gt
  refine ⟨s, s0, fun x => (le_total _ _).elim id fun k => ?_⟩
  rw [hs x k]; simp

section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L)
lemma norm_le_lem_1022 (L : MatrixMatrixSumStruct n) : ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖ad L ℝ x *ᵥ y‖ ≤ C * ‖x‖ * ‖y‖ :=
  matrix_linear_eq_lem_10708 (toLin'.toLinearMap ∘ₗ matrixDef_478 L ℝ)
variable (L J) in
def tensorLiouvilleDef_126 : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] ℝ := toBilin' (Lie.matrixMatrixDef_250 L J)
lemma integral_eq_lem_164 (x y : IsPolynomialRingsEqPred490 n ℝ) : tensorLiouvilleDef_126 L J x y = x ⬝ᵥ Lie.matrixMatrixDef_250 L J *ᵥ y := toBilin'_apply' _ _ _
lemma val_exists_lem {b : IsPolynomialRingsEqPred490 n ℝ} (h : b ∈ Lie.core_arithmetic_mem_lem_4 L J) :
    Lie.MatrixLinearNs1182 L J b - ad L ℝ b *ᵥ Lie.MatrixLinearNs1182 L J b = J + ad L ℝ b *ᵥ J := by
  have : (1 - ad L ℝ b) *ᵥ Lie.MatrixLinearNs1182 L J b = (1 + ad L ℝ b) *ᵥ J := by
    rw [Lie.MatrixLinearNs1182, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (tensor_liouville_prop_lem_2 h).isUnit]
  rwa [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
lemma matrix_linear_eq_zero_lem_1314 (s : ℝ) (x y : IsPolynomialRingsEqPred490 n ℝ) : ad L ℝ (s • x) *ᵥ y = s • ad L ℝ x *ᵥ y := by
  rw [matrix_linear_eq_lem_13338, map_smul, smul_mulVec, ← matrix_linear_eq_lem_13338]
include matrix_eq_zero_lem_168
lemma convex_measure_le_lem_2462 (x y : IsPolynomialRingsEqPred490 n ℝ) : tensorLiouvilleDef_126 L J x y = tensorLiouvilleDef_126 L J y x := by
  rw [integral_eq_lem_164, integral_eq_lem_164, dotProduct_mulVec, ← mulVec_transpose, show (Lie.matrixMatrixDef_250 L J)ᵀ = Lie.matrixMatrixDef_250 L J from matrix_eq_zero_lem_168.2.1, dotProduct_comm]
lemma matrix_linear_le_lem_1726 {b : IsPolynomialRingsEqPred490 n ℝ} (h : b ∈ Lie.pp L J) (x y : IsPolynomialRingsEqPred490 n ℝ) : tensorLiouvilleDef_126 L J (ad L ℝ b *ᵥ x) y = tensorLiouvilleDef_126 L J x (ad L ℝ b *ᵥ y) := by
  rw [integral_eq_lem_164, integral_eq_lem_164, mulVec_mulVec, ← sym matrix_eq_zero_lem_168 h, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
lemma matrix_linear_le_lem_2166 {b : IsPolynomialRingsEqPred490 n ℝ} (h : b ∈ Lie.core_arithmetic_mem_lem_4 L J) (x : IsPolynomialRingsEqPred490 n ℝ) : tensorLiouvilleDef_126 L J (ad L ℝ b *ᵥ x) (ad L ℝ b *ᵥ x) ≤ tensorLiouvilleDef_126 L J x x := by
  have : 0 ≤ x ⬝ᵥ _ *ᵥ x := h.2.posSemidef.dotProduct_mulVec_nonneg x
  rwa [← mulVec_mulVec, ← integral_eq_lem_164, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, map_sub, ← matrix_linear_le_lem_1726 matrix_eq_zero_lem_168 h.1, sub_nonneg] at this

theorem up (IsMvpolyPolyCardExistsPred10 : Bornology.IsBounded (Lie.core_arithmetic_mem_lem_4 L J)) : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.core_arithmetic_mem_lem_4 L J, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (1 + ε) • b ∈ Lie.core_arithmetic_mem_lem_4 L J → ε * ‖Lie.MatrixLinearNs1182 L J b‖ ≤ C := by
  obtain ⟨R, MatrixLinearNs1918, hR⟩ := IsMvpolyPolyCardExistsPred10.exists_pos_norm_le
  obtain ⟨s, s0, hs⟩ := norm_le_lem_262 matrix_eq_zero_lem_168.2
  obtain ⟨A, PolynomialRingsNs498, hA⟩ := norm_le_lem_1022 L
  obtain ⟨B, constantZero, hB⟩ := matrix_linear_eq_lem_10708 (tensorLiouvilleDef_126 L J)
  refine ⟨2 * (B * (‖J‖ + A * R * ‖J‖ + 1)) / s, by positivity, fun b hb ε e0 e1 h => ?_⟩
  have e := val_exists_lem hb
  generalize Lie.MatrixLinearNs1182 L J b = y at *
  have j : ‖J + ad L ℝ b *ᵥ J‖ ≤ ‖J‖ + A * R * ‖J‖ + 1 := (norm_add_le _ _).trans
    ((add_le_add le_rfl ((hA _ _).trans (by gcongr; exact hR b hb))).trans (lt_add_one _).le)
  have core_arithmetic_le_lem_4728 := matrix_linear_le_lem_2166 matrix_eq_zero_lem_168 h y
  have core_arithmetic_le_lem_2850 : 0 ≤ tensorLiouvilleDef_126 L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (integral_eq_lem_164 _ _).symm ▸ matrix_eq_zero_lem_168.2.posSemidef.dotProduct_mulVec_nonneg _
  have core_arithmetic_le_lem_3670 := ((le_abs_self _).trans (hB y _)).trans (mul_le_mul_of_nonneg_left j (by positivity))
  have core_arithmetic_le_lem_3792 : s * ‖y‖ ^ 2 ≤ tensorLiouvilleDef_126 L J y y := (integral_eq_lem_164 y y).symm ▸ hs y
  rw [← e] at core_arithmetic_le_lem_3670
  simp only [matrix_linear_eq_zero_lem_1314, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    convex_measure_le_lem_2462 matrix_eq_zero_lem_168 (ad L ℝ b *ᵥ y) y] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670
  rw [le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * (‖J‖ + A * R * ‖J‖ + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left core_arithmetic_le_lem_3670 (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left core_arithmetic_le_lem_3792 e0.le,
    mul_le_mul_of_nonneg_left e1 p]

theorem deriv_norm_integral_le_lem_2 (fr : Lie.MvpolyPolyCoeffStruct60) : ∃ c : ℝ, 0 < c ∧ ∀ b ∈ Lie.core_arithmetic_mem_lem_4 L J, ∀ ε : ℝ, 0 < ε → ε * ‖Lie.MatrixLinearNs1182 L J b‖ < c →
    (1 + ε) • b ∈ Lie.core_arithmetic_mem_lem_4 L J := by
  obtain ⟨s, s0, hs⟩ := norm_le_lem_262 matrix_eq_zero_lem_168.2
  obtain ⟨A, PolynomialRingsNs498, hA⟩ := matrix_linear_eq_lem_10708 ((toLin'.toLinearMap ∘ₗ matrixDef_478 L ℝ) ∘ₗ
    ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))).mulVecLin)
  obtain ⟨B, constantZero, hB⟩ := matrix_linear_eq_lem_10708 (tensorLiouvilleDef_126 L J)
  refine ⟨s / (2 * A * B), by positivity, fun b hb ε e0 h => ?_⟩
  obtain ⟨m, t, c, f, k, -⟩ := fr n L J matrix_eq_zero_lem_168 _ (Submodule.smul_mem _ (1 + ε) hb.1)
  refine k.2 fun a => not_le.1 fun t1 => ?_
  obtain ⟨-, c0, cp, matrix_linear_eq_lem_12938⟩ := f.pos a
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at matrix_linear_eq_lem_12938
  have matrix_linear_le_lem_2338 : ∀ x, (∀ a', a' ≠ a → ad L ℝ (c a') *ᵥ x = 0) → (1 + ε) • ad L ℝ b *ᵥ x = t a • ad L ℝ (c a) *ᵥ x :=
    fun x hx => by
      rw [← matrix_linear_eq_zero_lem_1314, f.sum, matrix_linear_eq_lem_13338, map_sum, sum_mulVec, Finset.sum_eq_single a (fun a' _ e => by
        rw [← matrix_linear_eq_lem_13338, matrix_linear_eq_zero_lem_1314, hx a' e, smul_zero]) (fun e => (e (Finset.mem_univ a)).elim), ← matrix_linear_eq_lem_13338, matrix_linear_eq_zero_lem_1314]
  obtain ⟨e, he⟩ : ∃ e, e = ad L ℝ (c a) *ᵥ J + ad L ℝ (c a) *ᵥ ad L ℝ (c a) *ᵥ J := ⟨_, rfl⟩
  have e1 : ad L ℝ (c a) *ᵥ e = e := by rw [he, mulVec_add, matrix_linear_eq_lem_12938, add_comm]
  have e2 := matrix_linear_le_lem_2338 e fun a' d => by
    have u : ad L ℝ (c a') *ᵥ ad L ℝ (c a) *ᵥ J = 0 := (f.matrix_linear_eq_lem_5210 a' a d).2
    have := matrix_linear_eq_lem_4996 (L := L) (c a') (c a)
    rw [show ad L ℝ (c a') *ᵥ c a = 0 from (f.matrix_linear_eq_lem_5210 a' a d).1, matrix_linear_eq_lem_13338, map_zero, eq_comm, sub_eq_zero] at this
    rw [he, mulVec_add, u, mulVec_mulVec, this, ← mulVec_mulVec, u, mulVec_zero, add_zero]
  have matrix_linear_eq_lem_9940 : tensorLiouvilleDef_126 L J e e = 2 * tensorLiouvilleDef_126 L J J e := by
    conv_lhs => congr; rw [he]
    rw [map_add, LinearMap.add_apply, matrix_linear_le_lem_1726 matrix_eq_zero_lem_168 cp, matrix_linear_le_lem_1726 matrix_eq_zero_lem_168 cp, matrix_linear_le_lem_1726 matrix_eq_zero_lem_168 cp, e1, e1, two_mul]
  have matrix_linear_eq_lem_662 : ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))) *ᵥ e = c a := by
    have mvpolyPolyDef_720 : ∀ x, (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ ad L ℝ (c a) *ᵥ x =
        -(ad L ℝ (c a) *ᵥ (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ x) := fun x => by
      rw [mulVec_mulVec, core_arithmetic_eq_lem_19686 matrix_eq_zero_lem_168 cp, neg_mulVec, mulVec_mulVec]
    have z : ad L ℝ J *ᵥ J = 0 := by linear_combination (norm := module) (2 : ℝ)⁻¹ • matrix_eq_lem_1910 (L := L) J J
    have matrix_linear_eq_of_matrix_lem_1076 : (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ J = J := by
      rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero]
    rw [smul_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, he, mulVec_add, mvpolyPolyDef_720, mvpolyPolyDef_720, mvpolyPolyDef_720, matrix_linear_eq_of_matrix_lem_1076, mulVec_neg, neg_neg,
      add_sub_add_right_eq_sub, sub_neg_eq_add, mulVec_add, matrix_eq_lem_1910 (c a), mulVec_neg, ideal_prime_iff_lem.1 cp]
    module
  have n0 : 0 < ‖e‖ := norm_pos_iff.2 fun z => c0 (by rw [← matrix_linear_eq_lem_662, z, mulVec_zero])
  have n1 : 1 ≤ A * ‖e‖ := le_of_mul_le_mul_right (by
    have := hA e e
    change ‖ad L ℝ (_ *ᵥ e) *ᵥ e‖ ≤ _ at this
    rw [matrix_linear_eq_lem_662, e1] at this
    rwa [one_mul]) n0
  rw [e1] at e2
  have core_arithmetic_le_lem_4728 := matrix_linear_le_lem_2166 matrix_eq_zero_lem_168 hb ((1 + ε) • e)
  have core_arithmetic_le_lem_2850 := congrArg (fun x => tensorLiouvilleDef_126 L J x ((1 + ε) • e)) (val_exists_lem hb)
  have core_arithmetic_le_lem_3670 := hB (Lie.MatrixLinearNs1182 L J b) e
  have core_arithmetic_le_lem_3792 : s * ‖e‖ ^ 2 ≤ tensorLiouvilleDef_126 L J e e := (integral_eq_lem_164 e e).symm ▸ hs e
  rw [mulVec_smul, e2] at core_arithmetic_le_lem_4728
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, matrix_linear_le_lem_1726 matrix_eq_zero_lem_168 hb.1, mulVec_smul, e2] at core_arithmetic_le_lem_2850
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  generalize Lie.MatrixLinearNs1182 L J b = y at *
  have p : 0 < tensorLiouvilleDef_126 L J e e := lt_of_lt_of_le (by positivity) core_arithmetic_le_lem_3792
  have matrix_linear_le_lem_2088 : t a * t a ≤ (1 + ε) * (1 + ε) := le_of_mul_le_mul_right (by linarith) p
  have t2 : t a ≤ 1 + ε := by nlinarith
  have core_arithmetic_le_lem_5312 : (1 + ε - t a) * tensorLiouvilleDef_126 L J y e ≤ ε * (B * ‖y‖ * ‖e‖) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans (mul_le_mul (by linarith) core_arithmetic_le_lem_3670 (abs_nonneg _) e0.le)
  have core_arithmetic_le_lem_5848 : s * ‖e‖ ≤ 2 * (ε * (B * ‖y‖)) := le_of_mul_le_mul_right (by nlinarith) n0
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith [mul_le_mul_of_nonneg_left core_arithmetic_le_lem_5848 PolynomialRingsNs498.le, mul_le_mul_of_nonneg_left n1 s0.le]
end

variable {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D)
lemma left : ∃ F : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, (∀ v, F (c.B *ᵥ v) = v) ∧ ∀ y ∈ D.X, F (D.co D.y₀ y) = c.cd y := by
  obtain ⟨F, hF⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  exact ⟨F, LinearMap.congr_fun hF, fun y h => by rw [← (c.bij.2 y h).2.2]; exact LinearMap.congr_fun hF _⟩
lemma matrix_linear_eq_lem_13114 {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : D.co D.y₀ (c.pt v) = c.B *ᵥ v := by
  rw [← (c.bij.2 _ (c.bij.1 v h).1).2.2, (c.bij.1 v h).2]

theorem artin_galois_prop_lem_1672 (diff_det_deriv_eq_lem : DiffOnDiffAnalyticStruct) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : D.ComplexAnalyticNs154 f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω := by
  obtain ⟨F, -, hF⟩ := left c
  refine ⟨fun ⟨φ, a, b⟩ => diff_det_deriv_eq_lem _ _ _ c.op.1 ((a.comp (fun v _ => (matrix_linear_prop_of_mvpoly_poly_lem_16 c.B.mulVecLin v).differentiableAt.differentiableWithinAt)
    fun v h => ⟨_, (c.bij.1 v h).1, matrix_linear_eq_lem_13114 c h⟩).congr fun v h => (b _ (c.bij.1 v h).1).trans (congrArg φ (matrix_linear_eq_lem_13114 c h))),
    fun h => ⟨fun ξ => f (c.pt (F ξ)), ?_, fun y hy => by beta_reduce; rw [hF y hy, (c.bij.2 y hy).2.1]⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ((h _ (c.bij.2 y hy).1).comp_of_eq (matrix_linear_prop_of_mvpoly_poly_lem_16 F _) (hF y hy)).differentiableAt.differentiableWithinAt

variable (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244)
include hc ce
lemma artinGaloisDef_26 {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : coreArithmeticDef_1744 _ (c.B *ᵥ v) ∈ Lie.core_arithmetic_mem_lem_4 D.L D.y₀ ∧
    c.pt v = Lie.MatrixLinearNs1182 D.L D.y₀ (coreArithmeticDef_1744 _ (c.B *ᵥ v)) := by
  obtain ⟨b, hb, e1, e2⟩ := matrix_linear_eq_of_matrix_lem_4 hc ce matrix_linear_mem_lem_1022 (c.bij.1 v h).1
  rw [← matrix_linear_eq_lem_13114 c h, e2, Lie.IsMvpolyPolyMvpolyLePred2, core_arithmetic_eq_lem_11126]
  exact ⟨hb, e1⟩
lemma matrix_linear_mem_lem_1432 {v : Fin c.N → ℂ} (h : coreArithmeticDef_1744 _ (c.B *ᵥ v) ∈ Lie.core_arithmetic_mem_lem_4 D.L D.y₀) : v ∈ c.Ω := by
  have m := c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)
  exact c.op.2.2.2.1 (m.2.2.trans (((ce D _ matrix_linear_mem_lem_1022).2.2 _ h).1.trans (core_arithmetic_mem_lem_522 (by
    rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact core_arithmetic_eq_lem_19226 D.mem _)).2)) ▸ m.1

theorem norm_eq_lem_64 : CoreArithmeticNs2062 c.Ω fun v => ‖c.pt v‖ := by
  obtain ⟨C, C0, h⟩ := up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, MatrixLinearNs1918, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨C * (R + 1), 1, by positivity, fun v r p q s => ?_⟩
  have m := s (mem_ball_self p)
  have := h _ (artinGaloisDef_26 c hc ce m).1 (r / (R + 1)) (by positivity) ((div_le_self p.le (by linarith)).trans q) (by
    rw [← map_smul, ← mulVec_smul]
    refine (artinGaloisDef_26 c hc ce (s ?_)).1
    rw [add_smul, one_smul, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left ((hR v m).trans_lt (lt_add_one R)) p)
  beta_reduce
  rwa [(artinGaloisDef_26 c hc ce m).2, pow_one, ← div_eq_mul_inv, le_div_iff₀' p, ← div_le_iff₀ (by positivity), ← div_mul_eq_mul_div]

theorem sum_mem_of_ideal_lem_10 (fr : Lie.MvpolyPolyCoeffStruct60) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω := by
  obtain ⟨a, a0, h⟩ := deriv_norm_integral_le_lem_2 D.mem fr
  obtain ⟨r, abelianHeightsDef_526, s⟩ := Metric.isOpen_iff.1 c.op.1 0 (matrix_linear_mem_lem_1432 c hc ce (by
    rw [mulVec_zero, map_zero]
    exact complex_analytic_eventually_lem_46 D.mem))
  refine ⟨min (r * a / (1 + a)) 1, by positivity, min_le_right _ _, fun v m x hx => ?_⟩
  have n := norm_nonneg (c.pt v)
  obtain ⟨ε, he⟩ : ∃ ε, ε = a / (1 + ‖c.pt v‖) := ⟨_, rfl⟩
  have e0 : 0 < ε := by rw [he]; positivity
  have e1 : ε ≤ a := he ▸ div_le_self a0.le (by linarith)
  have m1 : (1 + ε) • v ∈ c.Ω := matrix_linear_mem_lem_1432 c hc ce (by
    rw [mulVec_smul, map_smul]
    refine h _ (artinGaloisDef_26 c hc ce m).1 ε e0 ?_
    rw [← (artinGaloisDef_26 c hc ce m).2, he, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) a0)
  have log_sum_prod_exists_lem : ((1 + ε) / ε) • (x - v) ∈ c.Ω := s (by
    have := (mem_ball_iff_norm.1 hx).trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
    rw [div_right_comm, mul_div_assoc, ← he, lt_div_iff₀' (by positivity)] at this
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ e0]
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt this)
  have := c.op.2.1 m1 log_sum_prod_exists_lem (show 0 ≤ (1 + ε)⁻¹ by positivity) (show 0 ≤ ε / (1 + ε) by positivity) (by field_simp)
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity), div_mul_div_cancel₀ (by positivity), div_self e0.ne',
    one_smul, one_smul, add_sub_cancel] at this

omit c in
theorem matrix_linear_eq_lem_7046 (diff_det_deriv_eq_lem : DiffOnDiffAnalyticStruct) (linear_recurrence_eq_lem_320 : IsDiffOnDiffNormLePred8) : CombinatoricsGraphNs1064.IsAnalyticNormExistsPred2 := fun D β m a => by
  obtain ⟨c⟩ := ex hc ce diff_det_deriv_eq_lem D
  obtain ⟨F, -, hF⟩ := left c
  obtain ⟨C, k, h⟩ := (norm_eq_lem_64 c hc ce).mvpolyPolyDerivDef_50 linear_recurrence_eq_lem_320 c.op.2.1 c.op.1 (β := fun u => F (D.co D.y₀ (β u)))
    (fun u hu => ((matrix_linear_prop_of_mvpoly_poly_lem_16 F _).comp (a u hu)).differentiableAt.differentiableWithinAt)
    fun u hu => by beta_reduce; rw [hF _ (m hu)]; exact (c.bij.2 _ (m hu)).1
  exact ⟨C, k, fun u hu => by have := h u hu; rwa [hF _ (m hu), (c.bij.2 _ (m hu)).2.1] at this⟩

omit c in
theorem computable_eq_lem_4 (fr : Lie.MvpolyPolyCoeffStruct60) (diff_det_deriv_eq_lem : DiffOnDiffAnalyticStruct) : ArtinGaloisStruct8 := fun D c => by
  obtain ⟨δ, d0, d1, hδ⟩ := sum_mem_of_ideal_lem_10 c hc ce fr
  obtain ⟨R, -, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨{ carrier := {F | AnalyticOnNhd ℂ F c.Ω ∧ CoreArithmeticNs2062 c.Ω fun v => ‖F v‖}
            mul_mem' := fun a b => ⟨a.1.mul b.1, (a.2.mul b.2 fun _ => norm_nonneg _).mono fun _ _ => norm_mul_le _ _⟩
            add_mem' := fun a b => ⟨a.1.add b.1, (a.2.add b.2).mono fun _ _ => norm_add_le _ _⟩
            algebraMap_mem' := fun s => ⟨analyticOnNhd_const, CoreArithmeticNs2062.const ‖s‖⟩ }, fun F => ?_, fun F h z =>
    ⟨fun v m => ((ContinuousLinearMap.apply ℂ ℂ z).analyticAt _).comp (h.1.fderiv v m),
      h.2.tendsto_exists_lem c.op.1 h.1.differentiableOn z⟩, fun p => ⟨fun v _ => matrix_linear_prop_of_mvpoly_poly_lem_16 (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p) v,
      (CoreArithmeticNs2062.const R).mono fun v m => (norm_le_pi_norm v p).trans (hR v m)⟩, artin_galois_prop_lem_1672 c diff_det_deriv_eq_lem⟩
  have e : Set.EqOn F (fun v => F (c.cd (c.pt v))) c.Ω := fun v m => congrArg F (c.bij.1 v m).2.symm
  refine and_congr ((analyticOnNhd_congr c.op.1 e).trans (artin_galois_prop_lem_1672 c diff_det_deriv_eq_lem fun y => F (c.cd y)).symm)
    ⟨fun ⟨C, k, _, h⟩ => ⟨C * δ⁻¹ ^ k, k, fun y hy => ?_⟩, fun ⟨C, k, h⟩ =>
      ((CoreArithmeticNs2062.const C).mul (((CoreArithmeticNs2062.const 1).add (norm_eq_lem_64 c hc ce)).pow (fun _ => by positivity) k) fun _ => by positivity).mono
        fun v m => (congrArg _ (e m)).trans_le (h _ (c.bij.1 v m).1)⟩
  have n := norm_nonneg (c.pt (c.cd y))
  have := h _ _ (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (hδ _ (c.bij.2 y hy).1)
  rwa [inv_div, div_eq_mul_inv, mul_comm _ δ⁻¹, mul_pow, ← mul_assoc, (c.bij.2 y hy).2.1] at this

end PureShimura.ComplexAnalyticNs6.MatrixLinearNs984
