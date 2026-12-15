import Proofs.MatrixLinear.PContEq186
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.P
open Matrix Complex Filter Topology MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs2792 CoreArithmeticNs192.MatrixLinearNs1270
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2 PolynomialRingsMapsNs IsArtinGaloisExistsPred448)
open PureShimura.Lie (IsFinrankClosedConvexExistsPred)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30 IsDiffExistsPred10)
variable {D : PolynomialRingsNs280} {y y₁ : IsPolynomialRingsEqPred490 D.n ℝ} {M : ℕ}

theorem has_sum_eq_lem_18 {ι α : Type} [AddCommMonoid α] [TopologicalSpace α] {f g : ι → α} {a : α} (h : HasSum f a)
    (e : ∀ i, g i = f i) : HasSum g a := (funext e : g = f) ▸ h
theorem det_norm_abs_exists_lem {γ : matrixLinearDef_768 D.n} (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) : MatrixLinearNs34 D (artinGaloisDef_1108 ℝ γ) := ⟨isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 γ).1, matrix_linear_eq_lem_11240 h⟩
theorem norm_abs_exists_lem_24 (hc : IsFinrankClosedConvexExistsPred) : ∃ C, 0 ≤ C ∧ ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → ∀ y ∈ D.X, ∀ i j,
    |(γ.1 i j : ℝ)| ≤ C * ((1 + ‖y‖) * (1 + ‖arithmeticAction γ y‖)) := by
  obtain ⟨C, h⟩ := core_arithmetic_le_lem_104 (D := D)
  refine ⟨D.n * (C * C), mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg C), fun γ a y hy i j => ?_⟩
  obtain ⟨Y, -, b, rfl⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y hy
  generalize NormedSpace.exp (ad D.L ℝ Y) = e at b
  have u := (isUnit_iff_isUnit_det e).1 b.1
  have h1 := h (artinGaloisDef_1108 ℝ γ * e) ⟨by rw [det_mul]; exact (det_norm_abs_exists_lem a).1.mul u, L.MatrixLinearNs2814.mul (matrix_linear_eq_lem_11240 a) b.2⟩ i
  rw [← mulVec_mulVec] at h1
  refine (congrArg (fun A : CoreArithmeticNs1920 D.n ℝ => |A i j|) (mul_nonsing_inv_cancel_right e (artinGaloisDef_1108 ℝ γ) u).symm).trans_le ?_
  beta_reduce
  rw [mul_apply]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (abs_mul _ _).trans_le
      (mul_le_mul (h1 k).1 (h e ⟨u, b.2⟩ k j).2 (abs_nonneg _) ((abs_nonneg _).trans (h1 k).1))).trans_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, arithmeticAction]
  ring

theorem ncard_supp_eq_zero_of_lin_indep_lem (lv : F.CanonicalHeights) (h3 : 3 ∣ M) (hy : y ∈ D.X) (γ : D.core_arithmetic_eq_of_matrix_lem_476 M) (e : arithmeticAction γ.1 y = y) : γ = 1 := by
  have a := matrix_linear_eq_zero_lem_1236 (det_norm_abs_exists_lem (((lv D M).1 _).1 γ.2).1) y
  choose T hT using fun i j => (Int.natCast_dvd_natCast.2 h3).trans ((((lv D M).1 _).1 γ⁻¹.2).2 i j)
  have b : artinGaloisDef_1108 ℝ γ.1⁻¹ = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT i j))
    refine this.trans ?_
    simp [one_apply]
  rw [show artinGaloisDef_1108 ℝ γ.1 *ᵥ y = y from e, inv_eq_right_inv (matrix_linear_eq_lem_8980 γ.1).1, b] at a
  have z := core_arithmetic_exists_lem_600 (IsConvexMeasureExistsPred2 hy).2 (of T) a.symm
  exact inv_eq_one.1 (Subtype.ext (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    (hT i j).trans (mul_eq_zero_of_right _ (congrFun (congrFun z i) j))))))

theorem sum_mem_of_norm_lem_2 (c : ComplexAnalyticNs30 D) {ι : Type} {F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : ∀ i, D.ComplexAnalyticNs154 (F i)) {u : ι → ℝ} (hu : Summable u) {q : ℕ}
    (b : ∀ i, 0 ≤ u i ∧ ∀ y ∈ D.X, ‖F i y‖ ≤ u i * (1 + ‖y‖) ^ q) :
    (fun y => ∑' i, F i y) ∈ D.IsNormAbsExistsPred8 ∧ ∀ y ∈ D.X, Summable fun i => F i y := by
  classical
  refine ⟨⟨core_arithmetic_prop_of_compact_tendsto_lem c (l := atTop) (sum_eq_of_matrix_lem_268 h) fun K linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 => ?_, _, q, fun y hy =>
    tsum_of_norm_bounded (hu.hasSum.mul_right _) fun i => (b i).2 y hy⟩,
    fun y hy => .of_norm_bounded (hu.mul_right _) fun i => (b i).2 y hy⟩
  obtain ⟨R, hR⟩ := linear_recurrence_eq_lem_500.isBounded.exists_norm_le
  exact tendstoUniformlyOn_tsum (hu.mul_right ((1 + R) ^ q)) fun i y hy => ((b i).2 y (linear_recurrence_eq_lem_486 hy)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hR y hy)) q) (b i).1)

theorem cont_det_eq_lem (ch : PolynomialRingsMapsNs) : ContinuousOn (matrixMatrixDef_4 D) D.X :=
  ((((cont_det_norm_exists_lem _).comp ((cont_eq_lem_154.comp matrix_linear_eq_lem_9996).matrix_mul matrix_linear_eq_lem_9996)).matrix_det.norm).comp_continuousOn ((ch D).1 _ mvpoly_poly_coeff_le_lem_62).1).congr
    fun y _ => core_arithmetic_eq_lem_4392 y

variable (M y₁) in
def combinatoricsGraphDef_306 (γ : D.core_arithmetic_eq_of_matrix_lem_476 M) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := D.detDef_26 (tensorKronecker D y₁ * IsAbsPropPred2 D γ.1) y / D.detDef_26 (tensorKronecker D y₁) y
def core_arithmetic_le_lem_90 (h : y₁ ∈ D.X) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℝ := √(matrixMatrixDef_4 (IsCoreArithmeticEqPred2272 h) y)
theorem sqrt_sum_le_lem_2 (h : y₁ ∈ D.X) (y : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ core_arithmetic_le_lem_90 h y := Real.sqrt_nonneg _
theorem sum_eq_lem_640 (H : D.core_arithmetic_eq_of_matrix_lem_476 M → ℂ) (k : ℕ) : (∑' γ, H γ / D.detDef_26 (tensorKronecker D y₁ * IsAbsPropPred2 D γ.1) y ^ k) * D.detDef_26 (tensorKronecker D y₁) y ^ k =
    ∑' γ, H γ / combinatoricsGraphDef_306 y₁ M γ y ^ k := by
  simp only [← tsum_mul_right, combinatoricsGraphDef_306, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]

structure PolynomialRingsNs2228 : Prop where
  cn : IsDiffAbsExistsPred
  ch : PolynomialRingsMapsNs
  artinGaloisDef_260 : IsArtinGaloisExistsPred448
  hc : IsFinrankClosedConvexExistsPred
  matrix_linear_le_lem_368 : IsDiffExistsPred10
  lv : F.CanonicalHeights
variable (H : PolynomialRingsNs2228) (h₁ : y₁ ∈ D.X)
include H
theorem PolynomialRingsNs2228.polynomial_rings_eq_lem_90 (γ : D.core_arithmetic_eq_of_matrix_lem_476 M) : IsMatrixLinearEqPred634 D.L D.y₀ γ.1 := (((H.lv D M).1 _).1 γ.2).1
theorem norm_ne_zero_lem_20 (hy : y ∈ D.X) : (‖D.detDef_26 (tensorKronecker D y₁) y‖ * core_arithmetic_le_lem_90 h₁ y) ^ 2 = matrixMatrixDef_4 D y * matrixMatrixDef_4 D y₁ := by
  rw [mul_pow, core_arithmetic_le_lem_90, Real.sq_sqrt (show 0 ≤ matrixMatrixDef_4 (IsCoreArithmeticEqPred2272 h₁) y from norm_nonneg _), mul_comm, mul_comm (matrixMatrixDef_4 D y)]
  exact card_eq_lem_12 H.ch H.artinGaloisDef_260 h₁ hy
include h₁
theorem combinatorics_graph_ne_zero_lem_206 (hy : y ∈ D.X) : D.detDef_26 (tensorKronecker D y₁) y ≠ 0 := fun z =>
  (mul_pos (norm_lt_lem_84 H.ch H.artinGaloisDef_260 hy) (norm_lt_lem_84 H.ch H.artinGaloisDef_260 h₁)).ne' (by rw [← norm_ne_zero_lem_20 H h₁ hy, z]; simp)
theorem combinatorics_graph_lt_lem_650 (hy : y ∈ D.X) (ne : y ≠ y₁) : core_arithmetic_le_lem_90 h₁ y < 1 := by
  have := (H.cn D).2.2.2.1 y₁ h₁ y hy ne.symm
  rw [← card_eq_lem_12 H.ch H.artinGaloisDef_260 h₁ hy, mul_lt_iff_lt_one_left (pow_pos (norm_pos_iff.2 (combinatorics_graph_ne_zero_lem_206 H h₁ hy)) 2)] at this
  exact (Real.sqrt_lt' one_pos).2 (this.trans_eq (one_pow 2).symm)
theorem abs_eq_zero_lem_190 : core_arithmetic_le_lem_90 h₁ y₁ = 1 := Real.sqrt_eq_one.2 (mul_right_cancel₀ (pow_ne_zero 2 (norm_lt_lem_84 H.ch H.artinGaloisDef_260 h₁).ne')
  ((card_eq_lem_12 H.ch H.artinGaloisDef_260 h₁ h₁).trans (by ring)))

theorem abelian_heights_le_lem_14 : CombinatoricsGraphNs D.X (fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => arithmeticAction γ.1) (combinatoricsGraphDef_306 y₁ M) (core_arithmetic_le_lem_90 h₁) fun y => 1 + ‖y‖ where
  mem γ y hy := polynomial_rings_mem_lem_578 (H.polynomial_rings_eq_lem_90 γ) hy
  one y _ := core_arithmetic_eq_lem_248 y
  mul γ δ y hy := ⟨core_arithmetic_eq_lem_24950 _ _ y, by
    have := combinatorics_graph_ne_zero_lem_206 H h₁ (polynomial_rings_mem_lem_578 (H.polynomial_rings_eq_lem_90 δ) hy)
    rw [combinatoricsGraphDef_306, combinatoricsGraphDef_306, combinatoricsGraphDef_306, Subgroup.coe_mul, matrix_eq_lem_372, ← mul_assoc, (schemesCurvesDef_654 H.cn (H.polynomial_rings_eq_lem_90 δ) hy).2.1, (schemesCurvesDef_654 H.cn (H.polynomial_rings_eq_lem_90 δ) hy).2.1 (tensorKronecker D y₁)]
    field_simp⟩
  threeSiteGhzOrWittVar γ y hy := by
    have a := norm_pos_iff.2 (combinatorics_graph_ne_zero_lem_206 H h₁ hy)
    rw [combinatoricsGraphDef_306, (schemesCurvesDef_654 H.cn (H.polynomial_rings_eq_lem_90 γ) hy).2.1, norm_div, norm_mul, div_mul_eq_mul_div, div_eq_iff a.ne', mul_right_comm]
    refine (sq_eq_sq₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (sqrt_sum_le_lem_2 h₁ _)) (norm_nonneg _))
      (mul_nonneg (sqrt_sum_le_lem_2 h₁ _) (norm_nonneg _))).1 ?_
    rw [mul_pow, norm_ne_zero_lem_20 H h₁ (polynomial_rings_mem_lem_578 (H.polynomial_rings_eq_lem_90 γ) hy), mul_comm (core_arithmetic_le_lem_90 h₁ y), norm_ne_zero_lem_20 H h₁ hy, ← (schemesCurvesDef_654 H.cn (H.polynomial_rings_eq_lem_90 γ) hy).2.2,
      mul_right_comm]
  pos y hy := ⟨Real.sqrt_pos.2 (norm_lt_lem_84 (D := IsCoreArithmeticEqPred2272 h₁) H.ch H.artinGaloisDef_260 ((norm_mem_lem h₁).ge hy)), matrix_linear_le_lem_14 y⟩
  dec := by
    obtain ⟨C, c, h, -⟩ := (H.cn (IsCoreArithmeticEqPred2272 h₁)).2.2.2.2
    refine ⟨1 + C, 2, two_pos, fun y hy => ?_⟩
    obtain ⟨a, b, d, -⟩ := h y ((norm_mem_lem h₁).ge hy)
    rw [core_arithmetic_le_lem_90, Real.sq_sqrt a.le]
    linarith
  sum := by
    obtain ⟨C, C0, h⟩ := norm_abs_exists_lem_24 (D := D) H.hc
    have n := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => Finset.sum_nonneg (s := Finset.univ)
      fun (p : Fin D.n × Fin D.n) _ => abs_nonneg (γ.1.1 p.1 p.2 : ℝ)
    obtain ⟨m, s⟩ := matrix_linear_eq_of_inj_abs_lem (fun (γ : D.core_arithmetic_eq_of_matrix_lem_476 M) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j))))
      (fun γ => 1 + ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)|) 1 1 (fun γ => le_add_of_nonneg_right (n γ)) fun γ p => by
        rw [one_mul, pow_one]
        exact (Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
    refine ⟨m, _, s.mul_left ((1 + (Finset.univ : Finset (Fin D.n × Fin D.n)).card * C) ^ m), fun γ y hy => ?_⟩
    have a := Finset.sum_le_card_nsmul Finset.univ _ _ fun (p : Fin D.n × Fin D.n) _ => h _ (H.polynomial_rings_eq_lem_90 γ) y hy p.1 p.2
    have b := one_le_mul_of_one_le_of_one_le (matrix_linear_le_lem_14 y) (matrix_linear_le_lem_14 (arithmeticAction γ.1 y))
    have := n γ
    rw [nsmul_eq_mul] at a
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith

theorem sumDef_340 (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ F : D.core_arithmetic_eq_of_matrix_lem_476 M → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, (∀ γ, D.ComplexAnalyticNs154 (F γ)) →
    (∃ (C : ℝ) (p : ℕ), ∀ γ, ∀ y ∈ D.X, ‖F γ y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖arithmeticAction γ.1 y‖)) ^ p) →
    (∀ᶠ k in atTop, (fun y => ∑' γ, F γ y / D.detDef_26 (tensorKronecker D y₁ * IsAbsPropPred2 D γ.1) y ^ k) ∈ D.IsNormAbsExistsPred8 ∧
      ∀ y ∈ D.X, Summable fun γ => F γ y / D.detDef_26 (tensorKronecker D y₁ * IsAbsPropPred2 D γ.1) y ^ k) ∧
    TendstoUniformlyOn (fun k y => (∑' γ, F γ y / D.detDef_26 (tensorKronecker D y₁ * IsAbsPropPred2 D γ.1) y ^ k) * D.detDef_26 (tensorKronecker D y₁) y ^ k) (F 1) atTop O := by
  have K := abelian_heights_le_lem_14 (M := M) H h₁
  have cm : ContinuousOn (core_arithmetic_le_lem_90 h₁) D.X := ((cont_det_eq_lem (D := IsCoreArithmeticEqPred2272 h₁) H.ch).mono (norm_mem_lem h₁).ge).sqrt
  obtain ⟨r, abelianHeightsDef_526, r1, o⟩ := K.sum_ne_zero_of_abs_lem (l := 𝓝[D.X] y₁) (x := y₁) (eventually_mem_nhdsWithin.and
    ((continuous_const.add continuous_norm).continuousWithinAt.eventually_le_const (lt_add_one _)))
    (abs_eq_zero_lem_190 H h₁ ▸ cm y₁ h₁) (fun γ => (cm.comp (continuous_const.matrix_mulVec continuous_id).continuousOn (K.mem γ)) y₁ h₁)
    fun γ e => combinatorics_graph_lt_lem_650 H h₁ (K.mem γ y₁ h₁) fun z => e (ncard_supp_eq_zero_of_lin_indep_lem H.lv h3 h₁ γ z)
  refine ⟨_, o, fun F hF b => ⟨?_, by simp only [sum_eq_lem_640]; exact K.deriv_norm_eventually_lem b abelianHeightsDef_526 r1 fun _ h => h⟩⟩
  obtain ⟨c, -⟩ := H.matrix_linear_le_lem_368 D
  obtain ⟨C, n, h, -⟩ := (H.cn D).2.2.2.2
  have g1 := (h y₁ h₁).1
  filter_upwards [K.norm_eventually_lem_18 b] with k ⟨u, q, hu, e⟩
  refine sum_mem_of_norm_lem_2 c (fun γ => core_arithmetic_eq_lem_2016 (hF γ) (det_norm_ne_zero_lem H.cn _).1 (fun y hy => (div_ne_zero_iff.1 (K.mvpoly_poly_matrix_exists_lem_12 γ hy)).1) k)
    (hu.mul_right ((|C| / matrixMatrixDef_4 D y₁) ^ k)) (q := q + n * k)
    fun γ => ⟨mul_nonneg (e γ).1 (by positivity), fun y hy => ?_⟩
  have a := (K.norm_integral_eq_of_measurable_lem (F γ y) k γ hy).trans_le ((e γ).2 y hy)
  have s := norm_ne_zero_lem_20 H h₁ hy
  have p := mul_pos (norm_pos_iff.2 (combinatorics_graph_ne_zero_lem_206 H h₁ hy)) (K.pos y hy).1
  obtain ⟨g2, coreArithmeticDef_2204, -, artin_galois_eq_lem_10278, -⟩ := h y hy
  rw [combinatoricsGraphDef_306, div_pow, div_div_eq_mul_div, ← div_mul_eq_mul_div, norm_mul, norm_pow, mul_assoc, ← mul_pow] at a
  have artin_galois_eq_lem_1364 := (h y₁ h₁).2.1
  generalize ‖D.detDef_26 (tensorKronecker D y₁) y‖ * core_arithmetic_le_lem_90 h₁ y = ν at a s p
  generalize matrixMatrixDef_4 D y = G at s g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278
  generalize matrixMatrixDef_4 D y₁ = G₁ at s g1 artin_galois_eq_lem_1364 ⊢
  have n1 : ν ^ 2 ≤ ν := pow_le_of_le_one p.le
    ((sq_le_one_iff₀ p.le).1 (s.trans_le (mul_le_one₀ coreArithmeticDef_2204 g1.le artin_galois_eq_lem_1364))) two_ne_zero
  have z : 0 ≤ |C| / G₁ * (1 + ‖y‖) ^ n := mul_nonneg (div_nonneg (abs_nonneg C) g1.le) (by positivity)
  have polynomial_rings_not_lem_24 : 1 ≤ ν * (|C| / G₁ * (1 + ‖y‖) ^ n) := calc
    _ ≤ |C| * (1 + ‖y‖) ^ n * G := artin_galois_eq_lem_10278.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) g2.le)
    _ = ν ^ 2 * (|C| / G₁ * (1 + ‖y‖) ^ n) := by rw [s]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right n1 z
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) polynomial_rings_not_lem_24)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right a (pow_nonneg z k)).trans_eq (by rw [mul_pow, pow_add, pow_mul]; ring)

theorem matrix_linear_eq_lem_6374 (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ f ∈ D.IsNormAbsExistsPred8, ∃ E : ℕ → IsPolynomialRingsEqPred490 D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.ArtinGaloisNs1316 M k (E k) ∧ AbelianHeightsNs314 D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => f (arithmeticAction γ.1 y) / D.detDef_26 (tensorKronecker D y₁ * IsAbsPropPred2 D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.detDef_26 (tensorKronecker D y₁) y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, arithmeticAction γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (matrixMatrixDef_4 D y * matrixMatrixDef_4 D y₁) ^ k) atTop (𝓝 0) := by
  obtain ⟨O, o, s⟩ := sumDef_340 H h₁ h3
  obtain ⟨c, -⟩ := H.matrix_linear_le_lem_368 D
  have K := abelian_heights_le_lem_14 (M := M) H h₁
  refine ⟨O, o, fun f hf => ?_⟩
  have b : ∃ (C : ℝ) (p : ℕ), ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ y ∈ D.X, ‖f (arithmeticAction γ.1 y)‖ ≤ C * ((1 + ‖y‖) * (1 + ‖arithmeticAction γ.1 y‖)) ^ p :=
    let ⟨C, p, e⟩ := hf.2
    ⟨|C|, p, fun γ y hy => (e _ (K.mem γ y hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (matrix_linear_le_lem_14 y)) p) (by positivity) (abs_nonneg C))⟩
  obtain ⟨s1, s2⟩ := s (fun γ y => f (arithmeticAction γ.1 y)) (fun γ => (core_arithmetic_mem_lem_998 c (H.polynomial_rings_eq_lem_90 γ) hf).1) b
  have sq : ∀ k, ∀ y ∈ D.X, (‖∑' γ, f (arithmeticAction γ.1 y) / combinatoricsGraphDef_306 y₁ M γ y ^ k‖ * core_arithmetic_le_lem_90 h₁ y ^ k) ^ 2 = ‖∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 M, f (arithmeticAction γ.1 y) /
      D.detDef_26 (tensorKronecker D y₁ * IsAbsPropPred2 D γ.1) y ^ k‖ ^ 2 * (matrixMatrixDef_4 D y * matrixMatrixDef_4 D y₁) ^ k := fun k y hy => by
    rw [← sum_eq_lem_640, ← norm_ne_zero_lem_20 H h₁ hy, norm_mul, norm_pow]
    ring
  refine ⟨fun k y => ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 M, f (arithmeticAction γ.1 y) / D.detDef_26 (tensorKronecker D y₁ * IsAbsPropPred2 D γ.1) y ^ k, ?_,
    s2.congr_right fun y _ => congrArg f (core_arithmetic_eq_lem_248 y), fun y hy ne => ?_⟩
  · filter_upwards [s1, K.core_arithmetic_eq_lem_244 hf.2] with k ⟨m, matrix_linear_le_lem_2338⟩ ⟨B, e⟩
    refine ⟨⟨m, fun δ hδ y hy => ?_⟩, ⟨B ^ 2 / matrixMatrixDef_4 D y₁ ^ k, fun y hy => ?_⟩, fun y hy => (matrix_linear_le_lem_2338 y hy).hasSum⟩
    · have l := K.schemes_curves_eq_lem_2 (h := f) k ⟨δ, hδ⟩ hy
      simp only [deriv_norm_integral_le_lem, mvpoly_poly_eq_lem_1152, ← sum_eq_lem_640] at l
      rw [combinatoricsGraphDef_306, (schemesCurvesDef_654 H.cn (H.polynomial_rings_eq_lem_90 ⟨δ, hδ⟩) hy).2.1, mul_left_comm, ← mul_pow, div_mul_cancel₀ _ (combinatorics_graph_ne_zero_lem_206 H h₁ hy), mul_pow] at l
      exact mul_right_cancel₀ (pow_ne_zero k (combinatorics_graph_ne_zero_lem_206 H h₁ (K.mem ⟨δ, hδ⟩ y hy))) (l.trans (by unfold IsAbsPropPred2; ring))
    · rw [le_div_iff₀ (pow_pos (norm_lt_lem_84 H.ch H.artinGaloisDef_260 h₁) k), mul_assoc, ← mul_pow]
      exact (sq k y hy).symm.trans_le (pow_le_pow_left₀ (by unfold core_arithmetic_le_lem_90; positivity) (e y hy) 2)
  · simpa only [sq _ y hy, zero_pow two_ne_zero] using
      (K.mvpoly_poly_eq_lem_20 b hy fun γ => combinatorics_graph_lt_lem_650 H h₁ (K.mem γ y hy) (ne _ γ.2)).pow 2
omit h₁

theorem mvpoly_poly_card_ne_zero_lem_12 : MatrixLinearNs1270 := fun _ _ _ h3 _ h₁ => let ⟨O, o, h⟩ := matrix_linear_eq_lem_6374 H h₁ h3; ⟨_, O, o, fun _ => combinatorics_graph_ne_zero_lem_206 H h₁, h⟩
theorem tendsto_norm_eventually_lem : ∀ (D : PolynomialRingsNs280) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : CoreArithmeticNs1920 D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
    ‖D.detDef_26 g y₁‖ = matrixMatrixDef_4 D y₁ ∧ ∀ f ∈ D.IsNormAbsExistsPred8, ∃ E : ℕ → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, (∀ᶠ k in atTop, D.ArtinGaloisNs1316 M k (E k) ∧ AbelianHeightsNs314 D k (E k)) ∧
      TendstoUniformlyOn (fun k y => E k y * D.detDef_26 g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, arithmeticAction γ y ≠ y₁) →
        Tendsto (fun k => ‖E k y‖ ^ 2 * (matrixMatrixDef_4 D y * matrixMatrixDef_4 D y₁) ^ k) atTop (𝓝 0) := fun _ _ _ h3 _ h₁ =>
  let ⟨O, o, h⟩ := matrix_linear_eq_lem_6374 H h₁ h3
  ⟨_, O, o, rfl, fun f hf => (h f hf).imp fun _ e => ⟨e.1.mono fun _ a => ⟨a.1, a.2.1⟩, e.2⟩⟩

theorem combinatorics_graph_eq_lem_4636 : IsDetEventuallyPred := fun D M _ h3 y₁ h₁ => by
  obtain ⟨O, o, s⟩ := sumDef_340 H h₁ h3
  obtain ⟨c, -⟩ := H.matrix_linear_le_lem_368 D
  obtain ⟨C, C0, h⟩ := norm_abs_exists_lem_24 (D := D) H.hc
  obtain ⟨C₁, n, h', -⟩ := (H.cn D).2.2.2.2
  obtain ⟨B, hB⟩ := artinGaloisDef_934 ((LinearRecurrenceNatNs8.exp_eventually_of_matrix_lem fun y : D.X => (h' y y.2).2.2.2.2).map (matrix_linear_eq_lem_9996.matrix_map continuous_norm) fun _ => rfl)
  have s' := fun i j => s (fun γ y => (IsAbsPropPred2 D γ.1⁻¹ * E D (arithmeticAction γ.1 y)) i j)
    (fun γ => (core_arithmetic_mem_lem_998 c (H.polynomial_rings_eq_lem_90 γ) (((CoreArithmeticNs3780.const (IsAbsPropPred2 D γ.1⁻¹)).mul (core_arithmetic_eq_lem_15772 H.cn)) i j)).1) ⟨D.n * (C * B), 1, fun γ y hy => by
      have m := polynomial_rings_mem_lem_578 (H.polynomial_rings_eq_lem_90 γ) hy
      have a := h _ (H.polynomial_rings_eq_lem_90 γ⁻¹) _ m i
      rw [← core_arithmetic_eq_lem_24950, Subgroup.coe_inv, inv_mul_cancel, core_arithmetic_eq_lem_248] at a
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (norm_mul _ _).trans_le (mul_le_mul
        ((norm_intCast _).trans_le (a k)) (le_of_abs_le (hB ⟨_, m⟩ k j)) (norm_nonneg _) (by positivity))).trans_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring⟩
  let G : ℕ → IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ := fun k y =>
    of fun i j => ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 M, (IsAbsPropPred2 D γ.1⁻¹ * E D (arithmeticAction γ.1 y)) i j / D.detDef_26 (tensorKronecker D y₁ * IsAbsPropPred2 D γ.1) y ^ k
  have l : Tendsto (fun k => D.detDef_26 (tensorKronecker D y₁) y₁ ^ k • G k y₁) atTop (𝓝 (IsAbsPropPred2 D 1⁻¹ * E D (arithmeticAction 1 y₁))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      ((s' i j).2.tendsto_at (mem_of_mem_nhdsWithin h₁ o)).congr fun k => mul_comm _ _
  rw [inv_one, core_arithmetic_eq_lem_248, show IsAbsPropPred2 D 1 = 1 from matrix_eq_lem_1670, one_mul] at l
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (s' i j).1,
    ((continuous_id.matrix_det.tendsto _).comp l).eventually_ne (core_arithmetic_mem_lem_278 H.ch H.artinGaloisDef_260 h₁).u.ne_zero] with k a d
  have hs : ∀ y ∈ D.X, HasSum (fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => (D.detDef_26 (tensorKronecker D y₁ * IsAbsPropPred2 D γ.1) y ^ k)⁻¹ • (IsAbsPropPred2 D γ.1⁻¹ * E D (arithmeticAction γ.1 y)))
      (G k y) := fun y hy => Pi.hasSum.2 fun i => Pi.hasSum.2 fun j =>
    has_sum_eq_lem_18 ((a i j).2 y hy).hasSum fun γ => by simp only [div_eq_inv_mul]; rfl
  refine ⟨G k, fun i j => (a i j).1, fun z => d ((det_smul _ _).trans (mul_eq_zero_of_right _ z)), fun y hy =>
    ⟨(((hs y hy).mul_left _).mul_right _).unique (has_sum_eq_lem_18 hasSum_zero fun γ => ?_), fun δ hδ =>
      (hs _ (polynomial_rings_mem_lem_578 (H.polynomial_rings_eq_lem_90 ⟨δ, hδ⟩) hy)).unique (has_sum_eq_lem_18 ((((Equiv.mulRight (⟨δ, hδ⟩ : D.core_arithmetic_eq_of_matrix_lem_476 M)).hasSum_iff.2
        (hs y hy)).mul_left (IsAbsPropPred2 D δ)).const_smul (D.detDef_26 (IsAbsPropPred2 D δ) y ^ k)) fun γ => ?_)⟩⟩
  · have m := (matrix_linear_eq_lem_120 hy (core_arithmetic_mem_lem_812 (H.polynomial_rings_eq_lem_90 γ)).1 ((core_arithmetic_mem_lem_812 (H.polynomial_rings_eq_lem_90 γ)).2.2 y hy)).b
    rw [show (IsAbsPropPred2 D γ.1)⁻¹ = IsAbsPropPred2 D γ.1⁻¹ from inv_eq_right_inv (matrix_linear_eq_lem_8980 γ.1).1] at m
    beta_reduce
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc, mul_assoc, ← (core_arithmetic_mem_lem_278 H.ch H.artinGaloisDef_260 (polynomial_rings_mem_lem_578 (H.polynomial_rings_eq_lem_90 γ) hy)).a,
      ← mul_assoc (IsAbsPropPred2 D _), sub_mul, one_mul, matrix_eq_lem_1374 m, sub_self, smul_zero]
  · have z := schemesCurvesDef_654 (γ := δ) H.cn (H.polynomial_rings_eq_lem_90 ⟨δ, hδ⟩) hy
    simp only [Function.comp, Equiv.coe_mulRight, Subgroup.coe_mul, Matrix.mul_smul, smul_smul, core_arithmetic_eq_lem_24950]
    rw [← mul_assoc (IsAbsPropPred2 D δ), ← matrix_eq_lem_372, _root_.mul_inv_rev, mul_inv_cancel_left, matrix_eq_lem_372, ← mul_assoc (tensorKronecker D y₁), z.2.1, mul_pow,
      mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero k z.1), mul_one]

end PureShimura.CombinatoricsGraphNs1064.P
