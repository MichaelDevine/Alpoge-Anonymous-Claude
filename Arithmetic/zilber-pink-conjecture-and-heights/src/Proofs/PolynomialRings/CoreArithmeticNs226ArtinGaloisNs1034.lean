import Proofs.PolynomialRings.CoreArithmeticNs226AbelianHeightsLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.CoreArithmeticNs226
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.Z.ConvexMeasureSitesNs
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 IsDiffAbsExistsPred)
variable {s : ℕ} {w : LinearRecurrenceNs138 s} {D : PolynomialRingsNs280} {c : ComplexAnalyticNs30 D} {C : D.LinearRecurrenceNs6} {k : ℕ}

variable (D) in
def ArtinGaloisNs1034 (Ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℝ) (e : ℕ) (u : D.core_arithmetic_eq_of_matrix_lem_476 3 → ℝ) : Prop := (∀ y, 0 ≤ Ψ y) ∧ Summable u ∧ (∀ γ, 0 ≤ u γ) ∧ ∀ y ∈ D.X,
  (∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, Ψ (arithmeticAction γ.1 y) ≤ (1 + ‖y‖) ^ e * u γ) ∧ ∃ δ : D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, Ψ (arithmeticAction γ.1 y) ≤ u (γ * δ)
lemma matrix_linear_mem_of_norm_lem_8 (cn : IsDiffAbsExistsPred) (mult : complexAnalyticDef_122) (det_norm_eq_lem_14 : complexAnalyticDef_18) (polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 3 k fun y => C.θ 3 y i) : ∃ e, ∀ (n : ℕ) (C₀ : ℝ), 0 ≤ C₀ →
    ∃ u, ArtinGaloisNs1034 D (fun y => C₀ * ConvexMeasureNs736 (C.θ 3) (C.𝒯 3) k n y * matrixMatrixDef_4 D y ^ e) e u := by
  obtain ⟨e, u, mvpoly_poly_ideal_mem_lem_34, hu⟩ := mult D
  refine ⟨e, fun n C₀ C0 => ?_⟩
  obtain ⟨C₁, h⟩ := det_norm_eq_lem_14 D _ _ _ k (polynomial_rings_eq_lem_3516 C) polynomial_rings_iff_lem_218 (e + n)
  have matrixLinearDef_936 : ∀ y, 0 ≤ matrixMatrixDef_4 D y ^ e := fun y => pow_nonneg (norm_nonneg _) e
  have u0 : ∀ γ, 0 ≤ u γ := fun γ => nonneg_of_mul_nonneg_right ((matrixLinearDef_936 _).trans (hu _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 γ)) (by positivity)
  refine ⟨fun γ => C₀ * |C₁| * u γ, fun y => mul_nonneg (mul_nonneg C0 (polynomial_rings_le_lem_1384 n)) (matrixLinearDef_936 y), mvpoly_poly_ideal_mem_lem_34.mul_left _,
    fun γ => mul_nonneg (by positivity) (u0 γ), fun y m => ?_⟩
  obtain ⟨δ, d, b⟩ := h y m
  have matrix_linear_le_lem_2040 := CombinatoricsGraphNs1064.P.matrix_linear_le_lem_14 (arithmeticAction δ y)
  have polynomial_rings_le_lem_1078 : 1 ≤ 1 + ‖C.θ 3 y‖ ^ 2 * matrixMatrixDef_4 D y ^ k := le_add_of_nonneg_right (by unfold CombinatoricsGraphNs1064.matrixMatrixDef_4; positivity)
  have mvpoly_poly_eq_lem_1986 : ConvexMeasureNs736 (C.θ 3) (C.𝒯 3) k n y * (1 + ‖arithmeticAction δ y‖) ^ e ≤ |C₁| := by
    refine le_trans ?_ (b.trans (le_abs_self _))
    rw [ConvexMeasureNs736, mul_assoc, mul_pow, mul_comm (_ ^ n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ matrix_linear_le_lem_2040 (e.le_add_right n)) (pow_le_pow_right₀ polynomial_rings_le_lem_1078 (n.le_add_left e))
      (by positivity) (by positivity)) CoreArithmeticNs3500.card_le_lem_1208
  have polynomial_rings_eq_lem_4406 := (le_mul_of_one_le_right (polynomial_rings_le_lem_1384 n) (one_le_pow₀ matrix_linear_le_lem_2040)).trans mvpoly_poly_eq_lem_1986
  simp only [fun γ : D.core_arithmetic_eq_of_matrix_lem_476 3 => polynomial_rings_eq_lem_4214 cn (polynomial_rings_eq_lem_3516 C) polynomial_rings_iff_lem_218 γ.2 m n]
  refine ⟨fun γ => (mul_le_mul (mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 C0) (hu y m γ) (matrixLinearDef_936 _) (by positivity)).trans_eq (by ring),
    (⟨δ, d⟩ : D.core_arithmetic_eq_of_matrix_lem_476 3)⁻¹, fun γ => ?_⟩
  have := hu _ (polynomial_rings_mem_lem_224 d m) (γ * (⟨δ, d⟩ : D.core_arithmetic_eq_of_matrix_lem_476 3)⁻¹)
  rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, show (γ * (⟨δ, d⟩ : D.core_arithmetic_eq_of_matrix_lem_476 3)⁻¹).1 * δ = γ.1 from inv_mul_cancel_right _ _] at this
  refine (mul_le_mul_of_nonneg_left this (mul_nonneg C0 (polynomial_rings_le_lem_1384 n))).trans ?_
  rw [← mul_assoc, mul_assoc C₀]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 C0) (u0 _)

variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {β : LinearRecurrenceNs138 s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ} {F : (LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) → LinearRecurrenceNs138 s → ℂ} {Ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℝ}
  {u : D.core_arithmetic_eq_of_matrix_lem_476 3 → ℝ} {p : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N} (K : CardStruct150 (C.θ 3) i c₁ (D.submoduleAbsDef U p) F q m e' Ψ) (J : ArtinGaloisNs1034 D Ψ e u)
  (L : ConvexMeasureCellNs8 M 𝒜) (PolynomialRingsNs498 : 𝒜 0 = 1) (polynomial_rings_iff_lem_290 : ∀ α, MatrixLinearNs2350 D q α → ∃ i, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α = submoduleDef_162 δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L PolynomialRingsNs498 polynomial_rings_iff_lem_290 p1
lemma matrixLinearDef_1486 (h : CoreArithmeticStepNs2 (IsConvexMeasureLePred C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (l : SchemesCurvesNs922 c z 𝒜 c₀ β w) :
    ∃ v : D.core_arithmetic_eq_of_matrix_lem_476 M → ℝ, Summable v ∧ ∀ᶠ w' in 𝓝 w, ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, ‖core_arithmetic_eq_lem_20320 c (D.submoduleAbsDef U p) F (complexAnalyticDef_112 c γ z) w'‖ ≤ v γ := by
  obtain ⟨x, x1, matrix_linear_eq_lem_8048⟩ := complex_analytic_eventually_lem_34 h.1 i
  obtain ⟨a1, a2, -⟩ := l.self_of_nhds
  have mvpoly_poly_ideal_mem_lem_34 : Summable fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => u ⟨γ, core_arithmetic_le_lem_6248 (primeCardDef L) γ.2⟩ := J.2.1.comp_injective
    (i := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => (⟨γ, core_arithmetic_le_lem_6248 (primeCardDef L) γ.2⟩ : D.core_arithmetic_eq_of_matrix_lem_476 3)) fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have IsMvpolyPolyCardExistsPred10 : ∀ᶠ w' in 𝓝 w, 1 + ‖c.pt (z w')‖ ≤ 1 + ‖c.pt (z w)‖ + 1 := (continuousAt_const.add ((c.matrix_linear_eq_lem_6810.1 _ a2).continuousAt.comp
    a1.continuousAt).norm).eventually_le_const (lt_add_one _)
  refine ⟨_, (mvpoly_poly_ideal_mem_lem_34.mul_left ((1 + ‖c.pt (z w)‖ + 1) ^ e)).mul_left (x ^ e'), ?_⟩
  filter_upwards [matrix_linear_eq_lem_8048, l.eventually_nhds, h.2, IsMvpolyPolyCardExistsPred10] with w' matrix_linear_eq_lem_8048 l y r γ
  have := coreArithmeticDef_106 K J.1 L PolynomialRingsNs498 polynomial_rings_iff_lem_290 l (A := submodule_eq_lem_354 s) analyticAt_const x1 (fun j _ => matrix_linear_eq_lem_8048 j) c₁ γ.2
  have o := mvpoly_poly_ne_zero_lem_190 y.1 (X (.inr (0, c₁, c₁)) - 1) (by
    rw [map_sub, aeval_X, map_one, show IsConvexMeasureLePred C M 𝒜 c₀ p _ = _ from congrFun (polynomial_rings_eq_lem_2382 PolynomialRingsNs498 c₁ p) c₁, linear_recurrence_le_lem, div_self p1, sub_self])
  rw [map_sub, aeval_X, map_one, sub_eq_zero] at o
  rw [o, show of (submodule_eq_lem_354 s w') = 1 from Matrix.ext fun a b => by simp [submodule_eq_lem_354, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
    one_mul, mul_one] at this
  exact this.trans (mul_le_mul_of_nonneg_left (((J.2.2.2 _ (complex_analytic_mem_lem_156 l.self_of_nhds.2.1)).1 ⟨γ, core_arithmetic_le_lem_6248 (primeCardDef L) γ.2⟩).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r e) (J.2.2.1 _))) (by positivity))
lemma idealMatrixDetDef (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, CoreArithmeticNs3758 c (C.θ 3) c₁ p I z →
      ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 M, core_arithmetic_eq_lem_20320 c (D.submoduleAbsDef U p) F (complexAnalyticDef_112 c γ z) (linear_recurrence_le_lem (C.θ 3) c₁ p ∘ I) ≠ 0) :
    IsMvpolyPolyDetExistsPred4 (IsConvexMeasureLePred C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (IsAbsAbsLePred L C).model.polynomial_rings_prop_of_mvpoly_poly_lem_412 p hp
  obtain ⟨Ξ, h_step_hyp_60028⟩ : ∃ Ξ : (LinearRecurrenceNs138 s → _) → LinearRecurrenceNs138 s → ℂ, ∀ β w z, SchemesCurvesNs922 c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 M, core_arithmetic_eq_lem_20320 c (D.submoduleAbsDef U p) F (complexAnalyticDef_112 c γ z) w :=
    ⟨fun β w => ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 M, core_arithmetic_eq_lem_20320 c (D.submoduleAbsDef U p) F (complexAnalyticDef_112 c γ (Classical.epsilon fun z => SchemesCurvesNs922 c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.matrix_linear_eq_of_mvpoly_poly_lem_8 L artin_galois_eq_lem_6632 (Classical.epsilon_spec (p := fun z => SchemesCurvesNs922 c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        complex_analytic_prop_of_sum_lem f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, ?_, fun β w h n => ?_, fun β h e => ?_⟩
  · simp only [map_prod, eval_X]
    exact Finset.prod_ne_zero_iff.2 fun j hj => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0
  · simp only [map_prod, eval_X] at n
    obtain ⟨x, m, x0, e⟩ := (core_arithmetic_eq_of_matrix_lem_476 D C M _ 𝒜 c₀ L p hp p0).1 _ h.2.self_of_nhds.1 ⟨T, hT, n⟩
    obtain ⟨z, l, -⟩ := lift (c := c) L artin_galois_eq_lem_6632 core_arithmetic_eq_of_matrix_lem_476 hp p0 hT h n m x0 e
    refine ⟨fun β' k => (h_step_hyp_60028 β' w z ((l.and k).mono fun _ k => ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.trans k.2⟩)).trans
      (h_step_hyp_60028 β w z l).symm, ?_, fun A x combinatorics_graph_le_lem_1364 x1 matrix_linear_eq_lem_8048 j => ?_⟩
    · obtain ⟨v, schemesCurvesDef_666, core_arithmetic_eq_lem_15176⟩ := matrixLinearDef_1486 K J L PolynomialRingsNs498 polynomial_rings_iff_lem_290 p1 h l
      obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.eventually_nhds_iff_ball.1 (core_arithmetic_eq_lem_15176.and l)
      exact (sum_eq_of_diff_on_diff_lem abelianHeightsDef_526 schemesCurvesDef_666 (fun γ => diff_on_diff_prop_lem_22 f2 fun w' k => ⟨complex_analytic_eventually_lem_4 γ.2 (hr w' k).2.2.1 (hr w' k).2.1, (complex_analytic_mem_lem_84 γ.2 (hr w' k).2.2.1).1⟩)
        fun γ w' k => (hr w' k).1 γ).congr (l.eventually_nhds.mono fun w' k => (h_step_hyp_60028 β w' z k).symm)
    obtain ⟨δ, hδ⟩ := (J.2.2.2 _ (complex_analytic_mem_lem_156 l.self_of_nhds.2.1)).2
    have inj : Function.Injective fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => (⟨γ, core_arithmetic_le_lem_6248 (primeCardDef L) γ.2⟩ : D.core_arithmetic_eq_of_matrix_lem_476 3) * δ := fun _ _ k =>
      Subtype.ext (congrArg Subtype.val (mul_right_cancel k) :)
    rw [h_step_hyp_60028 β w z l, ← tsum_mul_left, ← tsum_mul_right, mul_comm (∑' γ, u γ)]
    exact (tsum_of_norm_bounded ((J.2.1.comp_injective inj).hasSum.mul_left (x ^ e')) fun γ =>
      (coreArithmeticDef_106 K J.1 L PolynomialRingsNs498 polynomial_rings_iff_lem_290 l combinatorics_graph_le_lem_1364 x1 matrix_linear_eq_lem_8048 j γ.2).trans (mul_le_mul_of_nonneg_left (hδ ⟨γ, core_arithmetic_le_lem_6248 (primeCardDef L) γ.2⟩) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj J.2.1 J.2.2.1 inj) (by positivity))
  obtain ⟨e1, z, l, b⟩ := matrix_linear_eq_lem_6612 (c := c) artin_galois_eq_lem_6632 core_arithmetic_eq_of_matrix_lem_476 L PolynomialRingsNs498 hp p0 h e
  rw [h_step_hyp_60028 β _ z l, e1]
  exact nz z b

omit K J L PolynomialRingsNs498 polynomial_rings_iff_lem_290 p1
theorem polynomial_rings_eq_lem_4752 : IsComplexAnalyticEqPred28 := by
  intro mvpoly_poly_coeff_eq_zero_lem_24 matrix_linear_eq_lem_9372 sec norm_exists_lem_134 finrankDef_12 cn _ _ _ mult matrix_det_eq_lem_218 tb det_norm_eq_lem_14 idealSubmoduleDef artin_galois_eq_lem_6632 complex_analytic_eq_lem_536 core_arithmetic_eq_lem_18454 core_arithmetic_eq_of_matrix_lem_476 D C p hp c₁ p1
  obtain ⟨c, -⟩ := norm_exists_lem_134 D
  obtain ⟨k, -, hk⟩ := (polynomial_rings_eq_lem_3516 C).full
  have polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 3 k fun y => C.θ 3 y i := fun i =>
    mul_one k ▸ (hk 1 _).2 ⟨X i, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩
  obtain ⟨s, I, bas⟩ := complex_analytic_exists_lem_24 (linear_recurrence_le_lem (C.θ 3) c₁ p)
  have ex : ∀ {M a} {𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ}, ConvexMeasureCellNs8 M 𝒜 → 𝒜 0 = 1 → ∃ c₀, C.θ M p c₀ ≠ 0 ∧
      PolynomialRingsNs852 (IsConvexMeasureLePred C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧ ∃ β z, CoreArithmeticStepNs2 (IsConvexMeasureLePred C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β
        (linear_recurrence_le_lem (C.θ 3) c₁ p ∘ I) ∧ SchemesCurvesNs922 c z 𝒜 c₀ β (linear_recurrence_le_lem (C.θ 3) c₁ p ∘ I) ∧ CoreArithmeticNs3758 c (C.θ 3) c₁ p I z := fun {M a 𝒜} L PolynomialRingsNs498 => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((IsAbsAbsLePred L C).model.ne p hp)
    have b : PolynomialRingsNs852 (IsConvexMeasureLePred C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [PolynomialRingsNs852, show (IsConvexMeasureLePred C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (polynomial_rings_eq_lem_2382 PolynomialRingsNs498 c₁ p)]
      exact ⟨bas.1, fun j => ((core_arithmetic_eq_of_matrix_lem_476 D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, linear_recurrence_eq_lem_96, hf⟩ := sec s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ artin_galois_eq_lem_7946 linear_recurrence_eq_lem_96
    obtain ⟨e, z, l, r⟩ := matrix_linear_eq_lem_6612 (c := c) artin_galois_eq_lem_6632 core_arithmetic_eq_of_matrix_lem_476 L PolynomialRingsNs498 hp p0 h (v.self_of_nhds artin_galois_eq_lem_7946).symm
    rw [e] at h l
    exact ⟨c₀, p0, b, β, z, h, l, r⟩
  obtain ⟨_, M₁, 𝒜₁, m1, a1, l1, -⟩ := core_arithmetic_eq_lem_18454 D 1 one_pos
  obtain ⟨-, -, -, -, z, -, -, matrix_linear_le_of_matrix_lem_2⟩ := ex (l1 _ m1 dvd_rfl) a1
  obtain ⟨v1, v2, -⟩ := c.bij.2 p hp
  have matrixMatrixDef_208 : z (linear_recurrence_le_lem (C.θ 3) c₁ p ∘ I) ∈ c.Ω := matrix_linear_le_of_matrix_lem_2.2.1 ▸ v1
  obtain ⟨U, matrix_linear_prop_lem_2132, h_step_hyp_32290, den⟩ := complex_analytic_eq_lem_536 D 3 _ _ _ three_pos dvd_rfl (polynomial_rings_eq_lem_3516 C) c s _ I z c₁ p hp bas matrix_linear_le_of_matrix_lem_2.1 matrix_linear_le_of_matrix_lem_2.2.1 p1 matrix_linear_le_of_matrix_lem_2.2.2
  obtain ⟨ρ, g, ind, tb⟩ := tb D c U p matrix_linear_prop_lem_2132
  obtain ⟨i, ρ', σ, P, polynomial_rings_lt_lem_158⟩ := matrix_linear_eq_lem_9372 s c.N ρ (fun a w => D.detDef_26 (g a) (c.pt (z w))) z _
    (fun a => polynomial_rings_eq_lem_5420 finrankDef_12 (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn _) matrix_linear_le_of_matrix_lem_2.1 matrixMatrixDef_208) matrix_linear_le_of_matrix_lem_2.1 (deriv_inj_prop_lem_4 finrankDef_12 (polynomial_rings_eq_lem_3516 C) hp p1 matrix_linear_le_of_matrix_lem_2) fun b h => ind b (den ρ g b h)
  obtain ⟨C₁, e₁, tb⟩ := tb s i ρ' σ P
  obtain ⟨T, hT, t0⟩ := (polynomial_rings_eq_lem_3516 C).model.polynomial_rings_prop_of_mvpoly_poly_lem_412 p hp
  obtain ⟨e, hj⟩ := matrix_linear_mem_of_norm_lem_8 cn mult det_norm_eq_lem_14 polynomial_rings_iff_lem_218
  obtain ⟨n, q, m, e', C₀, q0, C0, K⟩ := coreArithmeticDef_352 (c₁ := c₁) mvpoly_poly_coeff_eq_zero_lem_24 finrankDef_12 cn matrix_det_eq_lem_218 idealSubmoduleDef (polynomial_rings_eq_lem_3516 C) polynomial_rings_iff_lem_218 hp hT tb e
  obtain ⟨u, J⟩ := hj (1 + 2 * T.card) C₀ C0
  obtain ⟨a, M₀, 𝒜, m0, PolynomialRingsNs498, L, polynomial_rings_iff_lem_290⟩ := core_arithmetic_eq_lem_18454 D q q0
  have f1 := polynomial_rings_lt_lem_232 (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have statement_type_bridge := fun z' (b : CoreArithmeticNs3758 c (C.θ 3) c₁ p I z') γ => sum_eventually_lem_6 (W := D.submoduleAbsDef U p) f1
    ((polynomial_rings_eq_lem_6394 sec artin_galois_eq_lem_6632 (polynomial_rings_eq_lem_3516 C) hp p1 bas matrix_linear_le_of_matrix_lem_2 b).fun_comp fun v => c.cd (arithmeticAction γ (c.pt v)))
  obtain ⟨M, M0, d, nz⟩ := computable_eq_lem_18 (a := fun γ => core_arithmetic_eq_lem_20320 c (D.submoduleAbsDef U p) (coreArithmeticDef_2528 (C.θ 3) g P σ T c₁ n) (complexAnalyticDef_112 c γ z) (linear_recurrence_le_lem (C.θ 3) c₁ p ∘ I)) m0 (by
    obtain ⟨c₀, -, -, β, z', h, l, b⟩ := ex (L _ m0 dvd_rfl) PolynomialRingsNs498
    obtain ⟨v, schemesCurvesDef_666, core_arithmetic_eq_lem_15176⟩ := matrixLinearDef_1486 K J (L _ m0 dvd_rfl) PolynomialRingsNs498 polynomial_rings_iff_lem_290 p1 h l
    exact schemesCurvesDef_666.of_norm_bounded fun γ => (congrArg norm (statement_type_bridge z' b γ).symm).trans_le (core_arithmetic_eq_lem_15176.self_of_nhds γ)) (by
    rw [sum_eventually_lem_6 (z := complexAnalyticDef_112 c 1 z) (z' := z) f1 ((matrix_linear_le_of_matrix_lem_2.1.continuousAt.eventually (c.op.1.mem_nhds matrixMatrixDef_208)).mono fun w h =>
      (congrArg c.cd (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 _)).trans (c.bij.1 _ h).2), core_arithmetic_eq_lem_20320, if_pos h_step_hyp_32290, coreArithmeticDef_2528, matrix_linear_le_of_matrix_lem_2.2.1, v2]
    exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n polynomial_rings_lt_lem_158))
  obtain ⟨c₀, p0, b, -⟩ := ex (L M M0 d) PolynomialRingsNs498
  exact ⟨M, a, s, 𝒜, c₀, I, PolynomialRingsNs498, L M M0 d, p0, b, idealMatrixDetDef K J (L M M0 d) PolynomialRingsNs498 polynomial_rings_iff_lem_290 p1 artin_galois_eq_lem_6632 core_arithmetic_eq_of_matrix_lem_476 hp p0 f1 (polynomial_rings_prop_lem_1864 finrankDef_12 cn (polynomial_rings_eq_lem_3516 C) n)
    fun z' b' => (tsum_congr fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => statement_type_bridge z' b' γ).trans_ne nz⟩

end PureShimura.Z.CoreArithmeticNs226
