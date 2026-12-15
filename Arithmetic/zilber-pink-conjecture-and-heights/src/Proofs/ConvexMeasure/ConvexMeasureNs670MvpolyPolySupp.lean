import Proofs.ConvexMeasure.ConvexMeasureNs670MatrixEq760
import Proofs.ConvexMeasure.ConvexMeasureNs670PolynomialRings12
import Proofs.MatrixLinear.PContEq186

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs670
open Matrix Complex Metric Filter Topology MeasureTheory
open W (CoreArithmeticNs4008 norm_integral_eq_of_measurable_lem)
open CoreArithmeticNs3740 (derivDef_10 IsCardProdExistsPred12 ArtinGaloisNs3102 ArtinGaloisStruct496 IsPolynomialRingsIffPred CoreArithmeticNs938 IsPolynomialRingsNeZeroPred40 SubmoduleStruct32 IsFinrankLePred12 FinrankMeasurableSubmoduleStruct CoreArithmeticNs2252 IsAbsEqZeroPred)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsDiffAbsExistsPred)
variable {D : PolynomialRingsNs280} {gp : IsPolynomialRingsIffPred}

theorem mvpoly_poly_supp_eq_zero_lem_18 : D.co D.y₀ D.y₀ = 0 := by
  have := L.matrix_linear_eq_lem_3852 D.mem (L.matrix_linear_mem_lem_954 D.mem).1
  rw [← (L.matrix_linear_mem_lem_954 D.mem).2] at this
  rw [this]; ext i; simp [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, mvpoly_poly_eq_lem_10]
theorem matrix_linear_eq_lem_6312 {k τ a B : ℝ} (h : k * τ ^ 2 = 1) (t : 0 < τ) (b : 0 < B) : √a < B * τ ↔ k * a < B ^ 2 := by
  rw [Real.sqrt_lt' (by positivity), mul_pow, ← mul_lt_mul_iff_left₀ (pow_pos t 2) (b := k * a), mul_right_comm, h, one_mul]
theorem det_eq_of_cont_lem : Continuous fun p : CoreArithmeticNs1920 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℂ => (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * p.1.map ofReal * D.e2 p.2 * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).det :=
  ((((continuous_const.matrix_mul (continuous_fst.matrix_map continuous_ofReal)).matrix_mul
    (CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_9996.comp continuous_snd)).matrix_mul continuous_const).add continuous_const).matrix_det
def polynomial_rings_eq_lem_1228 (gp : IsPolynomialRingsIffPred) (D : PolynomialRingsNs280) (g : MatrixLinearNs74 gp D) : CoreArithmeticNs2252 D.n := g.1
theorem convex_measure_eq_lem_36 [MeasurableSpace (MatrixLinearNs74 gp D)] [BorelSpace (MatrixLinearNs74 gp D)] {ν} (h : IsAbsEqZeroPred D ν) : ∃ μ : Measure (MatrixLinearNs74 gp D), μ.IsMulLeftInvariant ∧
    MeasurableEmbedding (polynomial_rings_eq_lem_1228 gp D) ∧ μ.map (polynomial_rings_eq_lem_1228 gp D) = ν := by
  have em := IsClosedEmbedding.measurableEmbedding (f := polynomial_rings_eq_lem_1228 gp D) (gp D).1.isClosedEmbedding_subtypeVal
  have e := (em.map_comap ν).trans (Measure.restrict_eq_self_of_ae_mem (mem_of_superset (mem_ae_iff.2 h.1)
    fun g hg => ⟨⟨g, hg⟩, rfl⟩))
  refine ⟨_, ⟨fun g => em.map_injective ?_⟩, em, e⟩
  have := h.2.1 g g.2
  rw [← e] at this
  exact (Measure.map_map em.measurable (measurable_const_mul g)).trans ((Measure.map_map (Continuous.measurable
    (f := fun a : CoreArithmeticNs2252 D.n => ((g.1 * of a : CoreArithmeticNs1920 D.n ℝ) : CoreArithmeticNs2252 D.n)) (continuous_const_mul g.1)) em.measurable).symm.trans this)

variable {e : ℕ} {d : Fin 2 → ℕ} {S : IsMultiplicativeSpectrumPoint (MatrixLinearNs74 gp D) D.X e d} {l : IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] (Fin e → ℂ)}
theorem matrix_linear_le_lem_32 (cn : IsDiffAbsExistsPred) (combinatoricsGraphDef_234 : ArtinGaloisStruct496) (J : S.MatrixLinearNs44 (fun g x => IsCardProdExistsPred12 D g x) fun x => matrixMatrixDef_4 D x) (core_arithmetic_le_lem_1694 : S.y.1 = D.y₀) :
    ∀ g : MatrixLinearNs74 gp D, IsCardProdExistsPred12 D (g⁻¹).1 S.y = star (IsCardProdExistsPred12 D g S.y) := fun g => by
  have linear_recurrence_eq_lem_476 : tensorKronecker D S.y = 1 := by simp [tensorKronecker, core_arithmetic_le_lem_1694, mvpoly_poly_supp_eq_zero_lem_18, PolynomialRingsNs280.e2, L.sum_eq_zero_lem_176]
  have a := ((combinatoricsGraphDef_234 D _ S.y.2).2.2.1 _ (g⁻¹ • S.y).2).2.2.2 _ (mvpoly_poly_tot_deg_exists_lem_18 g)
  have b := J.core_arithmetic_eq_lem_90 g (g⁻¹ • S.y)
  rw [show g.1 *ᵥ (g⁻¹ • S.y).1 = S.y.1 from congrArg Subtype.val (smul_inv_smul g S.y),
    ((combinatoricsGraphDef_234 D (g.1 *ᵥ S.y.1) (g • S.y).2).2.2.1 _ S.y.2).1, linear_recurrence_eq_lem_476, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn (y := g.1 *ᵥ S.y.1) (g • S.y).2,
    CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn (g⁻¹ • S.y).2, star_one, one_mul] at a
  rw [smul_inv_smul] at b
  exact b.trans (inv_eq_of_mul_eq_one_right a)
theorem matrix_linear_mem_of_norm_lem_8 [MeasurableSpace (MatrixLinearNs74 gp D)] (em : MeasurableEmbedding (polynomial_rings_eq_lem_1228 gp D)) :
    ∀ x : D.X, Measurable fun g : MatrixLinearNs74 gp D => IsCardProdExistsPred12 D (g⁻¹).1 x := fun x => by
  have matrix_linear_eq_lem_2184 : (fun (g : CoreArithmeticNs2252 D.n) i j => (of g)⁻¹ i j) ∘ polynomial_rings_eq_lem_1228 gp D = fun g => polynomial_rings_eq_lem_1228 gp D g⁻¹ := rfl
  have m : Measurable fun g : MatrixLinearNs74 gp D => polynomial_rings_eq_lem_1228 gp D g⁻¹ := by rw [← matrix_linear_eq_lem_2184]; exact cont_measurable_matrix_eq_lem.comp em.measurable
  have c : Continuous fun a : CoreArithmeticNs1920 D.n ℝ => IsCardProdExistsPred12 D a x := (det_eq_of_cont_lem.comp (Continuous.prodMk_left (D.co D.y₀ x)) :)
  have c' : Continuous fun a : CoreArithmeticNs2252 D.n => IsCardProdExistsPred12 D a x := c
  exact (c'.measurable.comp m :)
theorem coreArithmeticDef_2748 (hA : ∀ x, S.A x = l (D.co D.y₀ x)) : Continuous fun g : MatrixLinearNs74 gp D => S.A (g • S.y) := by
  simp only [hA]
  exact l.continuous.comp (((L.core_arithmetic_eq_lem_4782 D).1 D.y₀ (sumDef_200 D).2).1.comp_continuous
    (continuous_subtype_val.matrix_mulVec continuous_const) fun g => (g • S.y).2)
theorem norm_exists_lem_166 (cn : IsDiffAbsExistsPred) (hq : ∀ x z, S.q x z = √(derivDef_10 D x z)) :
    ∀ R, ∃ M, ∀ (s : MatrixLinearNs74 gp D) (z : D.X), S.q S.y (s • S.y) ≤ R → ‖IsCardProdExistsPred12 D s z‖ ≤ M := fun R => by
  obtain ⟨B, _, b, -⟩ := (cn D).2.2.2.2
  obtain ⟨M, hM⟩ := ((((gp D).2.2.2.2 _ S.y.2).1 (R ^ 2)).prod (isCompact_closedBall 0 B)).exists_bound_of_continuousOn
    det_eq_of_cont_lem.continuousOn
  exact ⟨M, fun s z h => hM (s, D.co D.y₀ z) ⟨⟨s.2, (Real.sqrt_le_iff.1 ((hq _ _).ge.trans h)).2⟩,
    mem_closedBall_zero_iff.2 (b _ z.2).2.2.2.2⟩⟩
theorem IsAbsExistsPred256 (combinatoricsGraphDef_234 : ArtinGaloisStruct496) (hA : ∀ x, S.A x = l (D.co D.y₀ x)) (core_arithmetic_le_lem_1694 : S.y.1 = D.y₀) :
    ∀ a : ℂ, ‖a‖ = 1 → ∃ r : MatrixLinearNs74 gp D, r • S.y = S.y ∧ ∀ x, S.A (r • x) = a • S.A x := fun a h => by
  have b := (combinatoricsGraphDef_234 D D.y₀ (sumDef_200 D).2).2.2.2 (-a.arg)
  rw [← L.matrix_linear_eq_zero_lem_1314, show exp (-((-a.arg : ℝ) * I)) = a by simpa [h] using norm_mul_exp_arg_mul_I a] at b
  exact ⟨⟨_, (gp D).2.1 _⟩, convex_measure_mem_lem_216 ((b _ S.y.2).trans (by rw [core_arithmetic_le_lem_1694, mvpoly_poly_supp_eq_zero_lem_18, smul_zero])), fun x => by
    rw [hA, hA, ← map_smul]; exact congrArg l (b _ x.2)⟩

theorem proj (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (tr : ArtinGaloisNs3102) (combinatoricsGraphDef_234 : ArtinGaloisStruct496) (gp : IsPolynomialRingsIffPred) (nu : CoreArithmeticNs938) (cl : IsPolynomialRingsNeZeroPred40) (ha : SubmoduleStruct32) (ke : IsFinrankLePred12) : FinrankMeasurableSubmoduleStruct :=
    fun D => by
  obtain ⟨e, d, S, l, hy, hq, -, -, hA, -, J, hχ⟩ := coreArithmeticDef_62 tr combinatoricsGraphDef_234 gp nu cl (D := D) (t := fun _ => 1)
    ⟨fun _ => ⟨mvpoly_poly_tot_deg_exists_lem_18 (1 : MatrixLinearNs74 gp D), mul_one _, one_mulVec _, (sumDef_200 D).2⟩, fun v _ h => L.det_eq_lem_278 ((one_mulVec v).symm.trans (h 0))⟩
  replace J := J cn
  obtain ⟨ch, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨C, hC⟩ := ke D ν hν
  let _ : MeasurableSpace (MatrixLinearNs74 gp D) := borel _
  have : BorelSpace (MatrixLinearNs74 gp D) := ⟨rfl⟩
  obtain ⟨μ, _, em, rfl⟩ := convex_measure_eq_lem_36 (gp := gp) hν
  have c0 := S.coeff_eq_lem_2
  have core_arithmetic_le_lem_1694 : S.y.1 = D.y₀ := congrArg _ hy
  have polynomialRingsDef_766 : ∀ g : MatrixLinearNs74 gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  refine ⟨C, fun ε hε => ?_⟩
  obtain ⟨R, c, hR⟩ := hC ε hε
  obtain ⟨B, constantZero, WittSubspaceNs1172⟩ : ∃ B : ℝ, 0 < B ∧ R ≤ B ^ 2 := ⟨|R| + 1, by positivity, by nlinarith [le_abs_self R, abs_nonneg R]⟩
  obtain ⟨c₂, h₂⟩ := mvpoly_poly_abs_eq_lem_12 (small (3 * (S.c * B)) one_pos)
  refine ⟨(3 * (S.c * B)) ^ 2, max c c₂, fun k hk Φ m b => ?_⟩
  obtain ⟨τ, t0, t1, t2, -⟩ := h₂ k (le_of_max_le_right hk)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := hR k (le_of_max_le_left hk)
  have p0 : 0 < S.c * (B * τ) := by positivity
  clear hC hR hν h₂
  rw [em.integrable_map_iff] at linear_recurrence_eq_lem_486
  simp only [em.setIntegral_map, em.integral_map] at linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
  rw [← core_arithmetic_le_lem_1694] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := J.proj (matrix_linear_le_lem_32 cn combinatoricsGraphDef_234 J core_arithmetic_le_lem_1694) (matrix_linear_mem_of_norm_lem_8 em) (coreArithmeticDef_2748 hA) (norm_exists_lem_166 cn hq) (IsAbsExistsPred256 combinatoricsGraphDef_234 hA core_arithmetic_le_lem_1694) (k := k) (μ := μ)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) p0 (by linarith)
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos constantZero t0) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 (le_trans (setIntegral_mono_set linear_recurrence_eq_lem_486.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => WittSubspaceNs1172.trans (le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((matrix_linear_eq_lem_6312 t2 t0 constantZero).2 o))))) linear_recurrence_eq_lem_844) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 ch).2 fun v core_arithmetic_eq_lem_15176 => ?_, fun h log_height_discr_finrank_exists_lem => ?_⟩
  · obtain ⟨r, abelianHeightsDef_526, r1, K, K1, K2, PolynomialRingsNs1298⟩ := CombinatoricsGraphNs1064.P.sum_ne_zero_of_abs_lem ch core_arithmetic_eq_lem_15176
    obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(derivDef_10 D S.y x)) ((continuous_sub_right _).dotProduct
      (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
    have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
      by_cases ha : a ∈ ball v r
      exacts [⟨⟨_, K1 (PolynomialRingsNs1298 ha)⟩, fun _ => rfl⟩, ⟨sumDef_200 D, fun n => (ha n).elim⟩]
    choose p hp using this
    exact ((u1 _ p v r T abelianHeightsDef_526 (fun g => (((CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 ch).1 (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
      congrArg (IsCardProdExistsPred12 D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, PolynomialRingsNs1298 ha, rfl⟩).congr_of_eventuallyEq
      (mem_of_superset (ball_mem_nhds v abelianHeightsDef_526) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt
  obtain ⟨v1, v2, v3⟩ := core_arithmetic_eq_lem_20322 ⟨h, log_height_discr_finrank_exists_lem⟩
  rw [← ex] at v1 v3
  clear u1 core_arithmetic_eq_lem_20322 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
  refine ⟨(congrArg (norm_integral_eq_of_measurable_lem D k U) (polynomialRingsDef_766 ⟨h, log_height_discr_finrank_exists_lem⟩)).ge.trans ((J.norm_integral_eq_of_measurable_lem ⟨h, log_height_discr_finrank_exists_lem⟩ _ k).trans_le v1),
    fun i y my => (ex ((⟨h, log_height_discr_finrank_exists_lem⟩ : MatrixLinearNs74 gp D) • ⟨y, my⟩)).trans
    ((v2 (fun g => i g g.2) _).trans (congrArg _ (ex ⟨y, my⟩).symm)), fun φ δ ⟨ψ, p1, p2⟩ core_arithmetic_ne_zero_lem_70 => ?_⟩
  have sub : ball (0 : Fin e → ℂ) (3 * (S.c * (B * τ))) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have lt : ∀ x : D.X, S.q S.y x < 3 * (S.c * (B * τ)) → k * derivDef_10 D D.y₀ x < (3 * (S.c * B)) ^ 2 := fun x o =>
    (matrix_linear_eq_lem_6312 t2 t0 (by positivity)).1 (by rw [← core_arithmetic_le_lem_1694, ← hq]; linarith)
  have mp := fun a ha => lt _ ((S.norm_le_lem_1006 (sub ha)).trans_lt (mem_ball_zero_iff.1 (show a ∈ _ from ha)))
  have := v3 (fun a => φ (S.χ a)) δ ((p1.comp ((differentiableOn_pi.2 fun i => hχ (fun y => D.co D.y₀ y i)
    ⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).mono sub) fun a ha =>
      ⟨_, ⟨(S.χ a).2, mp a ha⟩, rfl⟩).congr fun a ha => p2 _ ⟨(S.χ a).2, mp a ha⟩) fun g o => by
    replace o := Set.mem_Iio.1 o
    have o' := mul_lt_mul_of_pos_left o c0
    have polynomial_rings_le_lem_1078 := (S.core_arithmetic_eq_lem_90 (x := g • S.y) (by linarith)).2
    simp only [polynomial_rings_le_lem_1078]
    rw [polynomialRingsDef_766, core_arithmetic_le_lem_1694]
    exact core_arithmetic_ne_zero_lem_70 g g.2 (by rw [← polynomialRingsDef_766]; exact lt _ (by nlinarith [S.c1, mul_pos constantZero t0]))
  rwa [S.prop_fld_28, polynomialRingsDef_766, core_arithmetic_le_lem_1694] at this
end PureShimura.ConvexMeasureNs670
