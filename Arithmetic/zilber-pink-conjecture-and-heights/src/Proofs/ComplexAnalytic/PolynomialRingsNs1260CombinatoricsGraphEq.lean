import Proofs.ComplexAnalytic.PolynomialRingsNs1260MatrixEq36

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 IsMvpolyPolyNormEqZeroPred polynomial_rings_eq_lem_776 matrix_linear_eventually_lem_124 ConvexMeasureNs2124 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 ConvexMeasureNs104 ArtinGaloisClosureNs IsMatrixLinearExistsPred384 CoreArithmeticNs1746 complex_analytic_mem_lem_108 analytic_mem_lem_2)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open Function.Periodic
variable {D : PolynomialRingsNs280}

theorem combinatorics_graph_eq_lem_462 {m : ℝ} (hm : 0 < m) {q : ℂ} (h : q ∈ ball (0 : ℂ) 1) (h0 : q ≠ 0) : ∃ u ∈ MatrixLinearNs4, qParam m u = q :=
  ⟨_, (norm_qParam_lt_iff hm 0 _).1 (by rw [qParam_right_inv hm.ne' h0]; simpa using h), qParam_right_inv hm.ne' h0⟩

theorem matrix_linear_le_of_mvpoly_poly_lem_2 {m C : ℝ} (hm : 0 < m) {f : ℂ → ℂ} (d : ∀ u ∈ MatrixLinearNs4, DifferentiableAt ℂ f u) (p : ∀ u ∈ MatrixLinearNs4, f (u + m) = f u)
    (b : ∀ u ∈ MatrixLinearNs4, ‖f u‖ ≤ C) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ ∀ u ∈ MatrixLinearNs4, F (qParam m u) = f u := by
  have combinatorics_graph_eq_lem_5482 : Function.Periodic (MatrixLinearNs4.indicator f) m := fun u => by
    have e : u + m ∈ MatrixLinearNs4 ↔ u ∈ MatrixLinearNs4 := by simp [MatrixLinearNs4]
    by_cases h : u ∈ MatrixLinearNs4
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h), p u h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e.1 h)]
  have d' : ∀ u ∈ MatrixLinearNs4, DifferentiableAt ℂ (MatrixLinearNs4.indicator f) u := fun u h => (d u h).congr_of_eventuallyEq
    (((isOpen_lt continuous_const continuous_im).eventually_mem h).mono fun _ h => Set.indicator_of_mem h f)
  have ev : ∀ᶠ z in comap im atTop, z ∈ MatrixLinearNs4 := preimage_mem_comap (Ioi_mem_atTop 0)
  refine ⟨cuspFunction m (MatrixLinearNs4.indicator f), fun q h => DifferentiableAt.differentiableWithinAt ?_,
    fun u h => (eq_cuspFunction hm.ne' combinatorics_graph_eq_lem_5482 u).trans (Set.indicator_of_mem h f)⟩
  by_cases h0 : q = 0
  · exact h0 ▸ differentiableAt_cuspFunction_zero hm combinatorics_graph_eq_lem_5482 (ev.mono d') (Asymptotics.IsBigO.of_bound C (ev.mono fun z h => by
      rw [Set.indicator_of_mem h, Pi.one_apply, norm_one, mul_one]; exact b z h))
  · obtain ⟨u, hu, rfl⟩ := combinatorics_graph_eq_lem_462 hm h h0
    exact differentiableAt_cuspFunction hm.ne' combinatorics_graph_eq_lem_5482 (d' u hu)

theorem matrix_linear_eq_lem_68 {N : ℕ} {Ω : Set (Fin N → ℂ)} (o : IsOpen Ω) (c : Convex ℝ Ω) {F : ℂ → Fin N → ℂ}
    (d : DifferentiableOn ℂ F (ball 0 1)) (m : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → F q ∈ Ω) : F 0 ∈ Ω := by
  by_contra n
  obtain ⟨l, hl⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) c o n
  have b : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
  have k : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → ‖cexp (l (F q))‖ < ‖cexp (l (F 0))‖ := fun q h h0 => by
    rw [norm_exp, norm_exp]; exact Real.exp_lt_exp.2 (hl _ (m q h h0))
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := ((((norm_eventually_eq_of_isLocalMax (f := fun q => cexp (l (F q))) (b.mono fun q h =>
    (l.differentiableAt.comp q (d.differentiableAt (isOpen_ball.mem_nhds h))).cexp) (b.mono fun q h => by
      by_cases h0 : q = 0
      exacts [h0 ▸ le_rfl, (k q h h0).le])).and b).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  exact (k q h2 h3).ne h1

theorem convex_measure_exists_lem_240 {m : ℝ} (hm : 0 < m) {β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} (mp : Set.MapsTo β MatrixLinearNs4 D.X)
    (matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) MatrixLinearNs4) (p : ∀ u ∈ MatrixLinearNs4, β (u + m) = β u) :
    ∃ β' : ℂ → IsPolynomialRingsEqPred490 D.n ℝ, Set.MapsTo β' (ball 0 1) D.X ∧ AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β' u)) (ball 0 1) ∧
      ContinuousAt β' 0 ∧ ∀ u ∈ MatrixLinearNs4, β' (qParam m u) = β u := by
  obtain ⟨c⟩ := norm_exists_lem_134 D
  obtain ⟨G, -, hG⟩ := ComplexAnalyticNs6.MatrixLinearNs984.left c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  choose F d hF using fun i => matrix_linear_le_of_mvpoly_poly_lem_2 (f := fun u => G (D.co D.y₀ (β u)) i) (C := C) hm (fun u h =>
    differentiableAt_pi.1 ((ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 G _).comp (matrix_linear_eq_lem_6810 u h)).differentiableAt i) (fun u h => by rw [p u h]) fun u h => by
      rw [hG _ (mp h)]; exact (norm_le_pi_norm _ i).trans (hC _ (c.bij.2 _ (mp h)).1)
  have e : ∀ u ∈ MatrixLinearNs4, (fun i => F i (qParam m u)) = c.cd (β u) := fun u h => (funext fun i => hF i u h).trans (hG _ (mp h))
  have d' : DifferentiableOn ℂ (fun q i => F i q) (ball 0 1) := differentiableOn_pi.2 d
  have m1 : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → (fun i => F i q) ∈ c.Ω := fun q h h0 => by
    obtain ⟨u, hu, rfl⟩ := combinatorics_graph_eq_lem_462 hm h h0
    exact e u hu ▸ (c.bij.2 _ (mp hu)).1
  have log_sum_prod_exists_lem : ∀ q ∈ ball (0 : ℂ) 1, (fun i => F i q) ∈ c.Ω := fun q h => by
    by_cases h0 : q = 0
    exacts [h0 ▸ matrix_linear_eq_lem_68 c.op.1 c.op.2.1 d' m1, m1 q h h0]
  have a := d'.analyticOnNhd isOpen_ball
  exact ⟨fun q => c.pt fun i => F i q, fun q h => (c.bij.1 _ (log_sum_prod_exists_lem q h)).1, AnalyticOnNhd.congr isOpen_ball
    (fun q h => (ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 c.B.mulVecLin _).comp (a q h)) fun q h => (ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 c (log_sum_prod_exists_lem q h)).symm,
    ContinuousAt.comp (f := fun q i => F i q) (c.matrix_linear_eq_lem_6810.1 _ (log_sum_prod_exists_lem 0 (mem_ball_self one_pos))).continuousAt
      (a 0 (mem_ball_self one_pos)).continuousAt, fun u h => by beta_reduce; rw [e u h, (c.bij.2 _ (mp h)).2.1]⟩

theorem discr_abs_eq_lem (n : ℕ) (B : ℝ) : {A : CoreArithmeticNs1920 n ℤ | AbelianHeightsNs314 B A}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (isCompact_closedBall (0 : ℤ) B).finite_of_discrete).subset
    fun _ h i j => mem_closedBall_zero_iff.2 (h i j)

theorem prod_eq_lem_506 : IsComplexAnalyticEqPred128 := fun _ _ us eq un D => by
  obtain ⟨c, hc⟩ := us D
  obtain ⟨c', he⟩ := eq D
  refine ⟨6 * c, fun m β T mp matrix_linear_eq_lem_6810 m0 matrix_linear_lt_lem_352 p => ?_⟩
  have ha : ∀ (Y δ κ : ℝ) t, 0 < δ → ‖t - Y * I‖ ≤ Y - δ → Y ≤ κ * δ → Eqv D (κ ^ c) (β (Y * I)) (β t) := fun Y δ κ t h1 h2 h3 => by
    have s : ball (Y * I) Y ⊆ MatrixLinearNs4 := fun u h => by
      have := (abs_lt.1 ((abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 h))).1
      simpa [MatrixLinearNs4] using this
    have b : t ∈ ball (Y * I) Y := mem_ball_iff_norm.2 (by linarith)
    have IsPolynomialRingsExistsPred146 := pos_of_mem_ball b
    exact matrix_linear_eq_lem_4676 (mp (s (mem_ball_self IsPolynomialRingsExistsPred146))) (mp (s b)) (pow_le_pow_left₀ (div_nonneg IsPolynomialRingsExistsPred146.le (by linarith))
      ((div_le_div_of_nonneg_left IsPolynomialRingsExistsPred146.le h1 (by linarith)).trans ((div_le_iff₀ h1).2 h3)) c) (hc β _ Y (mp.mono_left s) (matrix_linear_eq_lem_6810.mono s) t b)
  have E : ∀ x : ℕ, Eqv D ((x + 2) ^ (6 * c)) (β I) (β (I + x)) := fun x => by
    have x0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have k : ∀ z : ℝ, z ^ 2 ≤ x ^ 2 → Eqv D (((x + 2) ^ 3) ^ c) (β ((x ^ 2 + 1 : ℝ) * I)) (β (I + z)) := fun z h =>
      ha _ (1 / 2) _ _ one_half_pos ((abs_le_of_sq_le_sq' (by
        rw [Complex.sq_norm, normSq_apply]
        simp only [sub_re, add_re, I_re, ofReal_re, mul_re, ofReal_im, I_im, sub_im, add_im, mul_im]
        nlinarith) (by nlinarith)).2) (by nlinarith [pow_nonneg x0 3])
    have := complex_analytic_eq_lem_154 (by positivity) (by positivity) (matrix_linear_le_lem_556 (k 0 (by simp))) (k x le_rfl)
    rwa [ofReal_zero, add_zero, ofReal_natCast, ← mul_pow, ← pow_add, ← pow_mul] at this
  have tensorPower : ∀ n : ℕ, ∀ u ∈ MatrixLinearNs4, β (u + (n * m : ℕ)) = arithmeticAction (T ^ n).1 (β u) := fun n u h => by
    induction n with
    | zero => rw [zero_mul, Nat.cast_zero, add_zero]; exact (core_arithmetic_eq_lem_248 _).symm
    | succ n ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, p _ (complex_analytic_mem_lem_108 u h _), ih, pow_succ']; exact (core_arithmetic_eq_lem_24950 _ _ _).symm
  have i0 := mp analytic_mem_lem_2
  have rc : CombinatoricsGraphNs544 D β → T = 1 := fun ⟨B, h⟩ => by
    obtain ⟨B', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ : ∃ B' : ℝ, 2 ≤ B' ∧ 2 ^ c ≤ B' ∧ B ≤ B' :=
      ⟨max 2 (max (2 ^ c) B), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    obtain ⟨y, ⟨γ, g1, g2⟩, core_arithmetic_le_lem_1694⟩ := (h.and_eventually (eventually_gt_atTop
      (2 * ((discr_abs_eq_lem D.n (B' ^ c')).toFinset.card * m : ℕ) : ℝ))).exists
    have sumDef_200 : 0 < y := lt_of_le_of_lt (by positivity) core_arithmetic_le_lem_1694
    have IsMatrixLinearExistsPred62 : (y : ℂ) * I ∈ MatrixLinearNs4 := by simpa [MatrixLinearNs4] using sumDef_200
    lift γ to D.core_arithmetic_eq_of_matrix_lem_476 3 using g1
    obtain ⟨j, -, k, -, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (_ + 1))
      (t := (discr_abs_eq_lem D.n (B' ^ c')).toFinset) (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
      (f := fun j => (γ * T ^ j * γ⁻¹).1.1) fun j hj => by
        have l : ((j * m : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (Nat.mul_le_mul_right m (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
        have := complex_analytic_eq_lem_864 γ (ha y (y / 2) 2 (y * I + (j * m : ℕ)) (by positivity) (by
          rw [add_sub_cancel_left, norm_natCast]; linarith) (by linarith))
        exact (discr_abs_eq_lem _ _).mem_toFinset.2 ((((((he _ (polynomial_rings_mem_lem_578 γ (mp IsMatrixLinearExistsPred62))).2 _ (polynomial_rings_mem_lem_578 γ (mp (complex_analytic_mem_lem_108 _ IsMatrixLinearExistsPred62 _)))).2 _ this).2 B' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
          (g2.trans polynomial_rings_eq_lem_3516)).2 _ (γ * T ^ j * γ⁻¹).2 (by
            rw [tensorPower j _ IsMatrixLinearExistsPred62, Subgroup.coe_mul, Subgroup.coe_mul, core_arithmetic_eq_lem_24950, core_arithmetic_eq_lem_24950, Subgroup.coe_inv, matrix_linear_eq_lem_4446])).1)
    obtain ⟨C, hC⟩ := ((not_not.1 (mt injective_pow_iff_not_isOfFinOrder.2 fun i => ne (i (mul_left_cancel (mul_right_cancel
      (Subtype.ext (Units.ext e) : γ * T ^ j * γ⁻¹ = γ * T ^ k * γ⁻¹)))))).finite_powers.image
        fun A : D.core_arithmetic_eq_of_matrix_lem_476 3 => ‖fun i j => A.1.1 i j‖).bddAbove
    exact Subtype.ext (Units.ext ((un _ T.1.1 C 0 matrix_linear_lt_lem_352 fun n i j => by
      rw [pow_zero, mul_one]
      exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (T ^ n).1.1 i j) i)).trans (hC ⟨_, ⟨n, rfl⟩, rfl⟩)).2 rfl))
  have combinatorics_graph_eq_lem_5482 : T = 1 → ∃ b, MatrixLinearNs2860 D β b ∧ Eqv D ((m + 2) ^ (6 * c)) (β I) b := fun h => by
    have m1 : (0 : ℝ) < m := Nat.cast_pos.2 m0
    obtain ⟨β', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := convex_measure_exists_lem_240 m1 mp matrix_linear_eq_lem_6810 fun u hu => (p u hu).trans (h ▸ core_arithmetic_eq_lem_248 _)
    have z := a1 (mem_ball_self one_pos)
    refine ⟨β' 0, ⟨z, (a3.tendsto.comp (((qParam_tendsto m1).mono_right nhdsWithin_le_nhds).comp (tendsto_comap_iff.2
      (tendsto_id.congr fun y => by simp)))).congr' ((eventually_gt_atTop 0).mono fun y h => polynomial_rings_le_lem_1128 _ (by simpa [MatrixLinearNs4] using h))⟩, ?_⟩
    have witt_subspace_eq_lem_336 := norm_qParam_lt_one m1 analytic_mem_lem_2
    have := hc β' 0 1 a1 a2 _ (mem_ball_zero_iff.2 witt_subspace_eq_lem_336)
    rw [polynomial_rings_le_lem_1128 _ analytic_mem_lem_2, sub_zero] at this
    refine matrix_linear_eq_lem_4676 i0 z ((pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) ?_ c).trans (pow_le_pow_right₀ (by linarith)
      (by omega))) (matrix_linear_le_lem_556 this)
    have k : ‖qParam m I‖ * (1 / m + 1) ≤ 1 := by
      rw [norm_qParam, I_im, mul_one]
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← add_div]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_gt_three]) m1.le)
    rw [div_add_one m1.ne', ← mul_div_assoc, div_le_one m1] at k
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨(un _ T.1.1 ((‖β I‖ + (m + 2) ^ (6 * c) + 2) ^ c') (6 * c * c') matrix_linear_lt_lem_352 fun n => ?_).1, fun h => (combinatorics_graph_eq_lem_5482 h).imp fun _ h => h.1,
    rc, p I analytic_mem_lem_2 ▸ E m, fun b hb => ?_⟩
  · have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m1 : (0 : ℝ) ≤ m := m.cast_nonneg
    have n1 : (1 : ℝ) ≤ (n + 1) ^ (6 * c) := one_le_pow₀ (by linarith)
    have polynomial_rings_not_lem_24 : (0 : ℝ) ≤ (m + 2) ^ (6 * c) := by positivity
    have convexMeasureDef_106 := norm_nonneg (β I)
    have polynomial_rings_le_lem_1608 := le_mul_of_one_le_right (show 0 ≤ ‖β I‖ + (m + 2) ^ (6 * c) + 2 by positivity) n1
    rw [pow_mul _ (6 * c), ← mul_pow]
    refine ((((((he _ i0).2 _ (mp (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 _))).2 _ (E (n * m))).2 _ (le_trans (by linarith) polynomial_rings_le_lem_1608) ?_
      (le_trans (by linarith) polynomial_rings_le_lem_1608)).2 _ (T ^ n).2 (tensorPower n I analytic_mem_lem_2)).1 :)
    calc _ ≤ (((m : ℝ) + 2) * (n + 1)) ^ (6 * c) := pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨b', h1, h2⟩ := combinatorics_graph_eq_lem_5482 (rc ⟨‖b‖ + 1, ((hb.2.norm.eventually_lt_const (lt_add_one _)).mono fun y h =>
      ⟨1, one_mem _, by rw [core_arithmetic_eq_lem_248]; exact h.le⟩).frequently⟩)
    exact tendsto_nhds_unique h1.2 hb.2 ▸ h2

end PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
