import Proofs.ComplexAnalytic.RComplexAnalyticExists
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.R
open Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36 IsAbsExistsPred380)
open MatrixLinearNs2372.CurveReduction (IC polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs1650 MatrixLinearNs1270)
variable {g M m n : ℕ}

theorem combinatorics_graph_prop_of_card_norm_lem (sqrtNormIntegralDef : ArtinGaloisNs94) (artin_galois_le_lem_818 : IsExpNormAbsExistsPred2) {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (lv : ConvexMeasureCellNs8 g M 𝒯) {T : Finset (MatrixLinearNs1568 g M)} (hT : T ∈ 𝒯)
    (hc : T.card = 4 ^ g) {c₀ : MatrixLinearNs1568 g M} {β : ℂ → complexAnalyticDef_90 g} {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ᶠ t : ℝ in atTop, sym (β (t * I)) ∈ absDef_314 g ∧ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym (β (t * I))) c₀ ≠ 0 ∧
      (∀ c, ‖artin_galois_eq_lem_56 M c₀ (sym (β (t * I))) c‖ ≤ B) ∧ ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ T, artin_galois_eq_lem_56 M c₀ (sym (β (t * I))) c = 1) :
    CombinatoricsGraphNs544 β := by
  obtain ⟨c, C, -, H⟩ := artin_galois_le_lem_818 g M 𝒯 lv
  have hp : 1 ≤ B ^ 4 ^ g * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hB
  refine ⟨C * (1 + Real.log (B ^ 4 ^ g * B)), (h.mono fun t ⟨h1, h2, h3, x, h4, h5⟩ => ?_).frequently⟩
  obtain ⟨γ, -, -, e⟩ := H _ h1 T hT _ (Real.log_nonneg hp) (by
    generalize sym (β (t * I)) = τ at *
    have a1 : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ≤ B * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => by
      have := h3 c
      rwa [artin_galois_eq_lem_56, norm_div, div_le_iff₀ (norm_pos_iff.2 h2)] at this
    have a2 : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀‖ ^ 4 ^ g ≤ B * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ‖ := by
      simp only [artin_galois_eq_lem_56, Finset.prod_div_distrib, Finset.prod_const, hc] at h5
      rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ h2)] at h5
      rw [← norm_pow, ← h5, norm_mul]; exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_mul_le_iff₀ (by positivity), mul_assoc]
    refine (pow_le_pow_left₀ (norm_nonneg _) a1 _).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left a2 (by positivity))
  refine ⟨γ, fun i j => ?_⟩
  rw [IsAbsExistsPred380, complexAnalyticDef_36, matrix_eq_lem_2478 (CoreArithmeticNs4000.core_arithmetic_mem_lem_172 sqrtNormIntegralDef γ h1).1.1]; exact e i j
theorem combinatorics_graph_ne_zero_of_tendsto_lem (abs_eq_lem_212 : IsAnalyticEqPred) {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} {c' : ℝ} (ComplexAnalyticNs18 : Base g M c' 𝒯) {c₀ : MatrixLinearNs1568 g M}
    {β : ℂ → complexAnalyticDef_90 g} {b : complexAnalyticDef_90 g} (hb : MatrixLinearNs2860 β b) {x : ℝ → MatrixLinearNs1568 g M → ℂ} {a : MatrixLinearNs1568 g M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c)))
    (h : ∀ᶠ t : ℝ in atTop, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym (β (t * I))) c₀ ≠ 0 ∧ ∀ c, x t c = artin_galois_eq_lem_56 M c₀ (sym (β (t * I))) c) :
    matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym b) c₀ ≠ 0 ∧ ∀ c, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym b) c = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym b) c₀ * a c := by
  have h1 : ∀ c, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym b) c = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym b) c₀ * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (tendsto_eq_lem_634 abs_eq_lem_212 hb _) ((tendsto_eq_lem_634 abs_eq_lem_212 hb _).mul (hx c)) (h.mono fun t ht => by
      change matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M _ c = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M _ c₀ * x t c
      rw [ht.2, artin_galois_eq_lem_56, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨T, hT, e⟩ := ComplexAnalyticNs18.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ hb.1
  obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [ComplexAnalyticNs18.card T hT]; positivity)
  exact Finset.prod_ne_zero_iff.1 e i hi (by rw [h1, h0, zero_mul])
theorem combinatorics_graph_exists_lem_408 (sqrtNormIntegralDef : ArtinGaloisNs94) {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} {c' : ℝ} (ComplexAnalyticNs18 : Base g M c' 𝒯) {τ τ' : ArtinGaloisNs1088 g}
    (h : τ ∈ absDef_314 g) (h' : τ' ∈ absDef_314 g) (e : ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ')) :
    ∃ κ ∈ artin_galois_exists_of_submodule_lem g M, TensorLiouvilleNs68 (2 * M) κ.1 1 ∧ τ' = arithmeticAction κ.1 τ := by
  obtain ⟨γ, hγ, e⟩ := ComplexAnalyticNs18.sep _ h _ h' e
  rcases ComplexAnalyticNs18.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ with c | c
  · exact ⟨γ, hγ, c, e⟩
  let ε : IsMultiplicativeSpectrumPoint g := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : combinatoricsGraphDef_32 ε.1 = -1 := by ext i j; simp [ε, combinatoricsGraphDef_32, one_apply]
  have a : ∀ x, artinGaloisDef_1512 (combinatoricsGraphDef_32 ε.1) x = x := fun x => by rw [q]; exact ((sqrtNormIntegralDef g).2.2.1 x).2
  refine ⟨γ * ε, mul_mem hγ (Subgroup.subset_closure fun x _ => ⟨1, one_ne_zero, by rw [(sqrtNormIntegralDef g).1, a, one_smul]⟩),
    CoreArithmeticNs4000.matrix_zmod_iff_lem_18.2 ?_, ?_⟩
  · rw [Submonoid.coe_mul, map_mul, CoreArithmeticNs4000.matrix_zmod_iff_lem_18.1 c, ← map_mul]; simp [ε]
  · rw [e, (sqrtNormIntegralDef g).1, (sqrtNormIntegralDef g).1, Submonoid.coe_mul, CoreArithmeticNs4000.matrix_eq_lem_772,
      (((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 ε).1).2 τ h).2.2 _ ((sqrtNormIntegralDef g).2.1 γ).1, a]

theorem convexMeasureDef_2 (sqrtNormIntegralDef : ArtinGaloisNs94) (H : IsCoreArithmeticLtPred76) (abs_eq_lem_212 : IsAnalyticEqPred) (artin_galois_le_lem_818 : IsExpNormAbsExistsPred2) (pu : PolynomialRingsStruct390) (matrix_linear_le_of_matrix_lem_2 : IsPolynomialRingsLtPred112) : CombinatoricsGraphNs804 := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ r y k β convex_measure_exists_lem_240 R D C P i ⟨s, hs, hz⟩
  have hξ : ∀ i, ξ i ∈ mvpolyPolyDef_588 T := fun i => witt_subspace_mem_lem_138 D.mod.pos (D.mod.hs i).1
  choose a ha using fun j => tendsto_exists_lem_18 pu ((matrix_linear_le_of_matrix_lem_2 g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y _ D.mod.basis hξ C (P.matrix_linear_le_of_matrix_lem_2 i)).1 j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendsto_eq_lem_426 hz hs)
  have pt : ∀ᶠ x : ℝ in atTop, ArtinGaloisNs1958 I c₀ (lin_indep_iff_of_mvpoly_poly_lem (β i (x * Complex.I))) (matrix_linear_iff_of_mvpoly_poly_lem_2 (β i (x * Complex.I))) (β i (x * Complex.I)).2 ∧
      Is I X (β i (x * Complex.I)).2 t := (convexMeasureDef_898.eventually core_arithmetic_eventually_lem_48).mono fun x hx => by
    obtain ⟨a1, φ, -, a2⟩ := C.matrix_linear_nonempty_lem_12 _ ((P.matrix_linear_le_of_matrix_lem_2 i).2 _ hx)
    exact ⟨a1, (funext a2 : (β i (x * Complex.I)).2 = _) ▸ complex_analytic_eq_lem_854 φ hξ D.ty⟩
  obtain ⟨h_norm_lt_hyp_22, ⟨𝒯, polynomial_rings_prop_lem_952, hq⟩, -⟩ := lv
  have ⟨hM, h4, _, c', _, _, _, _, _, _, ComplexAnalyticNs18⟩ := polynomial_rings_prop_lem_952
  have r1 : ∀ b, MatrixLinearNs2860 (fun u => complexAnalyticDef_116 false (β i u).1) b → _ := fun b hb =>
    combinatorics_graph_ne_zero_of_tendsto_lem abs_eq_lem_212 ComplexAnalyticNs18 hb (fun c => ha (I.u c)) (pt.mono fun x hx => ⟨hx.1.2.2.1, fun c => (hx.1.2.2.2.2.2 c).1⟩)
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine ⟨fun _ => ?_, by simp⟩
    have IsMvpolyPolyCardExistsPred10 : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have hB : 1 ≤ ‖a‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨b, hb⟩ := P.lim i false (P.mvpoly_poly_eq_lem_1530 i false (combinatorics_graph_prop_of_card_norm_lem sqrtNormIntegralDef artin_galois_le_lem_818 polynomial_rings_prop_lem_952 ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and IsMvpolyPolyCardExistsPred10).mono fun x ⟨⟨⟨p1, _, p2, _, _, core_arithmetic_ne_zero_lem_70⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (core_arithmetic_ne_zero_lem_70 c).1 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (core_arithmetic_ne_zero_lem_70 c).1.symm)).trans q.2.1⟩)))
    obtain ⟨b', hb'⟩ := P.lim i true (P.mvpoly_poly_eq_lem_1530 i true (combinatorics_graph_prop_of_card_norm_lem sqrtNormIntegralDef artin_galois_le_lem_818 polynomial_rings_prop_lem_952 ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and IsMvpolyPolyCardExistsPred10).mono fun x ⟨⟨⟨_, p1, _, p2, _, core_arithmetic_ne_zero_lem_70⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (core_arithmetic_ne_zero_lem_70 c).2 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (core_arithmetic_ne_zero_lem_70 c).2.symm)).trans q.2.2.1⟩)))
    obtain ⟨e1, e2⟩ := r1 b hb
    obtain ⟨f1, f2⟩ := combinatorics_graph_ne_zero_of_tendsto_lem abs_eq_lem_212 ComplexAnalyticNs18 hb' (fun c => ha (I.u' c))
      (pt.mono fun x hx => ⟨hx.1.2.2.2.1, fun c => (hx.1.2.2.2.2.2 c).2⟩)
    have matrix_linear_eq_lem_9940 : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (pt.mono fun x hx => hx.2.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := combinatorics_graph_exists_lem_408 sqrtNormIntegralDef ComplexAnalyticNs18 hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, matrix_linear_eq_lem_9940, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    refine ⟨κ, linear_recurrence_eq_lem_486, CoreArithmeticNs4000.MatrixLinearNs774.polynomial_rings_eq_lem_88 linear_recurrence_eq_lem_500 (Nat.mul_dvd_mul_left 2 h_norm_lt_hyp_22), b, e1, hb, ?_⟩
    rwa [complexAnalyticDef_36, ← linear_recurrence_eq_lem_320, core_arithmetic_eq_lem_766]
  · refine ⟨by simp, fun _ h1 => ?_⟩
    obtain ⟨b, hb⟩ := P.lim i false h1
    obtain ⟨-, matrix_linear_le_lem_2040, -, -, -, -, -, -, b₀, hb₀⟩ := D.ty
    obtain ⟨S₁, nz⟩ := complex_analytic_prop_lem_100 H one_pos hb.1
    obtain ⟨w, hw⟩ := nz b₀
    obtain ⟨c, b₁, k, e, hc⟩ := complex_analytic_exists_lem_40 hM h4 (b₀ + (2 * ((1 : ℕ) : ℤ)) • w)
    obtain ⟨j, hj⟩ := complex_analytic_exists_lem_118 S₁ b₁ k
    have e0 : a (I.u c) = 0 := by
      by_cases IsConvexMeasureExistsPred82 : c ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds
          (pt.mono fun x hx => hx.2.2.2.2.2.2.1 c IsConvexMeasureExistsPred82)
      have h0 := (hb₀ c fun x => ⟨w x - 2 * k x, by
        have := congrFun e x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one] at this
        linear_combination hc x - M * this⟩).resolve_left IsConvexMeasureExistsPred82
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).pow (o c₁)) (((ha I.z).pow (o c)).mul (ha (I.ρ c)))
        (pt.mono fun x hx => (hx.2.2.2.2.2.2.2.1 c IsConvexMeasureExistsPred82).1)
      rwa [z0, zero_pow h0.ne', zero_mul, pow_eq_zero_iff matrix_linear_le_lem_2040.ne'] at this
    rw [complex_analytic_eq_lem_990 hM one_pos hc, (r1 b hb).2 c, e0, mul_zero, mul_zero, ← e] at hj
    exact hw (by simpa using hj)

end MatrixLinearNs2372.ComplexAnalyticNs108.R
