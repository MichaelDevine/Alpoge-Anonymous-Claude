import Proofs.MatrixLinear.CoreArithmeticNs3740CardIff18
import Proofs.CombinatoricsGraph.PSumEq18
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.CoreArithmeticNs1540
open Matrix Filter Topology Metric CoreArithmeticNs192.MatrixLinearNs1270
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (polynomial_rings_mem_lem_578 core_arithmetic_eq_lem_248 core_arithmetic_eq_lem_24950 matrix_eq_lem_372 schemesCurvesDef_654 matrix_linear_le_lem_14)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)

theorem matrix_linear_le_lem_2338 (n : ℕ) : ∃ m : ℕ, ∀ d ≤ n, Summable fun A : CoreArithmeticNs1920 d ℤ => (1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)|)⁻¹ ^ m := by
  have o : ∀ d (A : CoreArithmeticNs1920 d ℤ), 1 ≤ 1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)| := fun d A => le_add_of_nonneg_right (by positivity)
  choose m h using fun d => matrix_linear_eq_of_inj_abs_lem (fun (A : CoreArithmeticNs1920 d ℤ) (p : Fin d × Fin d) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
    congrFun e (i, j)) _ 1 1 (o d) fun A p => by
      linarith [Finset.single_le_sum (f := fun p : Fin d × Fin d => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
  exact ⟨(Finset.range (n + 1)).sup m, fun d l => (h d).of_nonneg_of_le (fun _ => by positivity) fun A => pow_le_pow_of_le_one
    (by positivity) (inv_le_one_of_one_le₀ (o d A)) (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l)))⟩
theorem core_arithmetic_eq_lem_244 {G A : Type} [Group G] {X : Set A} {a : G → A → A} {j : G → A → ℂ} {μ t : A → ℝ} (K : CombinatoricsGraphNs X a j μ t) {h : A → ℂ}
    {c k : ℕ} {u : G → ℝ} (hu : Summable u) (h1 : ∀ γ, ∀ x ∈ X, (t x * t (a γ x))⁻¹ ^ c ≤ u γ) {D : ℝ} (CoreArithmeticNs646 : 0 ≤ D)
    (hD : ∀ y ∈ X, ‖h y‖ * μ y ^ k ≤ D * (t y)⁻¹ ^ (2 * c)) : ∃ B : ℝ, ∀ y ∈ X, ‖deriv_norm_integral_le_lem a j k h y‖ * μ y ^ k ≤ B := by
  refine ⟨∑' γ, D * (2 ^ c * u γ), fun x hx => ?_⟩
  have matrix_det_ne_zero_of_lin_indep_lem_4 : BddBelow (Set.range fun γ : G => t (a γ x)) :=
    ⟨1, Set.forall_mem_range.2 fun γ => (K.pos _ (K.mem γ x hx)).2⟩
  obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ := Real.lt_sInf_add_pos (Set.range_nonempty fun γ : G => t (a γ x)) one_pos
  have m := K.mem δ x hx
  obtain ⟨p1, a1⟩ := K.pos _ m
  have h2 : ∀ γ, ‖mvpoly_poly_eq_lem_1152 a j k h γ (a δ x) * (μ (a δ x) ^ k : ℝ)‖ ≤ D * (2 ^ c * u γ) := fun γ => by
    have a2 := (K.pos _ (K.mem γ _ m)).2
    have a3 := csInf_le matrix_det_ne_zero_of_lin_indep_lem_4 ⟨γ * δ, rfl⟩
    simp only [(K.mul γ δ x hx).1] at a3 hδ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), K.norm k γ m]
    refine (hD _ (K.mem γ _ m)).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ (mul_le_mul_of_nonneg_left (h1 γ _ m) (by positivity))) CoreArithmeticNs646)
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ c
    rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 := tsum_of_norm_bounded ((hu.mul_left (2 ^ c)).mul_left D).hasSum h2
  rw [tsum_mul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ∑' γ, mvpoly_poly_eq_lem_1152 a j k h γ (a δ x) = _ from K.schemes_curves_eq_lem_2 k δ hx, norm_mul, norm_pow] at h3
  rw [← K.threeSiteGhzOrWittVar δ x hx]
  exact le_of_eq_of_le (by ring) h3
theorem primeIntegralPrimeDef_4 {D : PolynomialRingsNs280} (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) {ι : Type} {F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : ∀ i, D.ComplexAnalyticNs154 (F i)) {u : ι → ℝ} (hu : Summable u) {q : ℕ}
    (b : ∀ i, 0 ≤ u i ∧ ∀ y ∈ D.X, ‖F i y‖ ≤ u i * (1 + ‖y‖) ^ q) {y} (hy : y ∈ D.X) {v} (e : D.pm D.y₀ *ᵥ v = v) :
    HasSum (fun i => W.matrix_eq_lem_36 D v (F i) y) (W.matrix_eq_lem_36 D v (fun y => ∑' i, F i y) y) := by
  obtain ⟨w, rfl⟩ : ∃ w, c.B *ᵥ w = v := e ▸ ComplexAnalyticNs6.ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem c L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 v
  obtain ⟨r, abelianHeightsDef_526, s, K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := CombinatoricsGraphNs1064.P.sum_ne_zero_of_abs_lem c (c.bij.2 y hy).1
  obtain ⟨R, hR⟩ := linear_recurrence_eq_lem_500.isBounded.exists_norm_le
  have p : ∀ z : ℂ, c.cd y + z • w ∈ ball (c.cd y) r →
      Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + z • c.B *ᵥ w) = c.pt (c.cd y + z • w) := fun z q => by
    rw [← (c.bij.2 y hy).2.2, ← mulVec_smul, ← mulVec_add, ← ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 c (s q)]
    exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
      rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
        (c.bij.1 _ (s q)).1
  exact Complex.hasSum_deriv_of_summable_norm (U := {z : ℂ | c.cd y + z • w ∈ ball (c.cd y) r}) (hu.mul_right ((1 + R) ^ q))
    (fun i => (((CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 c).1 (h i)).comp (f := fun z : ℂ => c.cd y + z • w) (by fun_prop) fun z m => s m).congr
      fun z m => congrArg (F i) (p z m)) (isOpen_ball.preimage (f := fun z : ℂ => c.cd y + z • w) (by fun_prop))
    (fun i z m => by
      rw [p z m]
      exact ((b i).2 _ (linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_320 m))).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (hR _ (linear_recurrence_eq_lem_320 m))) q) (b i).1)) (by simpa using abelianHeightsDef_526)

theorem core_arithmetic_eq_lem_9758 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : IsHasSumNormLePred2 := fun n => by
  obtain ⟨m, matrix_linear_le_lem_2338⟩ := matrix_linear_le_lem_2338 n
  refine ⟨4 * m + 2, by omega, fun D l M a k h C _ _ hh b IsNormNormLePred => ?_⟩
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := CombinatoricsGraphNs1064.P.norm_abs_exists_lem_24 (D := D) L.matrix_linear_eq_lem_10916
  obtain ⟨u, hu, h1⟩ : ∃ u : D.core_arithmetic_eq_of_matrix_lem_476 M → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖arithmeticAction γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, ((matrix_linear_le_lem_2338 _ l).comp_injective (i := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (matrix_linear_le_lem_14 _) (matrix_linear_le_lem_14 _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (combinatorics_graph_le_lem_676 γ.2) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : CombinatoricsGraphNs D.X (fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => arithmeticAction γ.1) (fun γ => D.detDef_26 (IsAbsPropPred2 D γ.1)) (fun y => √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 γ.2) u, fun y _ => core_arithmetic_eq_lem_248 y, fun γ δ y u => ⟨core_arithmetic_eq_lem_24950 _ _ y,
      (congrArg (D.detDef_26 · y) (matrix_eq_lem_372 γ.1 δ.1)).trans ((schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 δ.2) u).2.1 _)⟩, fun γ y u => by
        rw [← (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 γ.2) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, matrix_linear_le_lem_14 y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, PolynomialRingsNs1206, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) (show 2 * (a + 2 * m) ≤ k by nlinarith))
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, D.ComplexAnalyticNs154 (CombinatoricsGraphNs1064.idealIdealDef D γ.1 k h) := fun γ => CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_2016 (CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_998 c (combinatorics_graph_le_lem_676 γ.2) ⟨hh, C, a, b⟩).1
    (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn _).1 (fun y hy => (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 γ.2) hy).1) k
  have IsMvpolyPolyCardExistsPred10 : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖CombinatoricsGraphNs1064.idealIdealDef D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)), fun y hy => by
      obtain ⟨matrixLinearDef_936, g1, -, g2, -⟩ := g y hy
      have linear_recurrence_eq_lem_486 := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (matrix_linear_le_lem_14 _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (matrix_linear_le_lem_14 y)) m)))) PolynomialRingsNs1206))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one matrixLinearDef_936.le g1 two_ne_zero)) matrixLinearDef_936.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  obtain ⟨B, hB⟩ := core_arithmetic_eq_lem_244 K hu h1 PolynomialRingsNs1206 hE
  exact ⟨⟨(CombinatoricsGraphNs1064.P.sum_mem_of_norm_lem_2 c ho (hu.mul_left _) IsMvpolyPolyCardExistsPred10).1, fun γ i y hy => K.schemes_curves_eq_lem_2 k ⟨γ, i⟩ hy⟩, ⟨B ^ 2, fun y hy => by
    rw [← Real.sq_sqrt (g y hy).1.le, pow_right_comm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hB y hy) 2⟩, fun y hy v e => primeIntegralPrimeDef_4 c ho (hu.mul_left _) IsMvpolyPolyCardExistsPred10 hy e⟩

end PureShimura.CoreArithmeticNs3740.CoreArithmeticNs1540
