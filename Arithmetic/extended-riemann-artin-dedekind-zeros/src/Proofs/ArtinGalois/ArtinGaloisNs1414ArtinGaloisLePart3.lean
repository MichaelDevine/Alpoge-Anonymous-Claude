module
public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs954ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs954ArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs954Abs548
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureLe
public import Proofs.ArtinGalois.ConvexMeasureNs1894SumLt90
public import Proofs.ArtinGalois.ArtinGaloisNs2898ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs572ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisHostNsHostArtinGaloisEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2670 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b (artinGaloisDef_226 F (core_arithmetic_eq_lem_22754 F j)) (E.artinGaloisDef_548 (artinGaloisDef_480 F (core_arithmetic_eq_lem_22754 F j))) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.artinGaloisDef_1474 j) := by
  intro κ k
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs954.artin_galois_prop_lem_772 (L := L)
  obtain ⟨coreArithmeticDef_1054, hW⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs954.artin_galois_ne_lem_34 (L := L)
  obtain ⟨cN, hN⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720.ArtinGaloisNs2898.artin_galois_le_lem_1068 (L := L)
  obtain ⟨IsSumEqPred54, h_le_hyp_11748⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764.ConvexMeasureNs1894.artin_galois_le_lem_3332 (L := L) (k + κ + 7)
  refine ⟨max (max (max cF coreArithmeticDef_1054) (max cN IsSumEqPred54)) 1, ?_⟩
  intro E hE F hM j
  obtain ⟨h_step_hyp_52022, h_step_hyp_4208, h_step_hyp_53818, matrix_eq_lem_1888, hfc⟩ := hF E (hE.mono (by omega)) F
  have h_eq_hyp_636 := hW E (hE.mono (by omega)) F j
  have hε := h_le_hyp_11748 E (hE.mono (by omega))
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have h_step_hyp_43264 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m F.y := ⟨h_step_hyp_52022.1, h_step_hyp_52022.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_step_hyp_52022.2.2.2.1⟩
  have h_step_hyp_17464 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m F.mvpolyPolyDef_720 := ⟨h_step_hyp_53818.1, h_step_hyp_53818.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_step_hyp_53818.2.2.2.1⟩
  have core_arithmetic_eq_lem_17954 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m F.s := ⟨matrix_eq_lem_1888.1, matrix_eq_lem_1888.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, matrix_eq_lem_1888.2.2.2.1⟩
  have hUX : MatrixLinearNs1134 F.X := convex_measure_eq_lem_6298 (E' := fun ω k => F.CombinatoricsGraphNs270 k ω) F.deriv_norm_eventually_lem
  have h_step_hyp_21556 : MatrixLinearNs1134 (fun ω k => F.CombinatoricsGraphNs270 k ω) := convex_measure_eq_lem_7358 (E := F.X) (E' := fun ω k => F.CombinatoricsGraphNs270 k ω) F.deriv_norm_eventually_lem
  have h_step_hyp_53298 : ∀ i : Fin F.M, MatrixLinearNs1134 (F.CombinatoricsGraphNs270 i) := by
    intro i
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : Fin F.M => convexMeasureDef_696 E.w.D F.q₁) i) :=
      fun y => ⟨fun _ => y, rfl⟩
    exact MatrixLinearNs1134.comp h_step_hyp_21556 (convex_measure_prop_of_surj_lem_8 _ hs)
  have h_step_hyp_25760 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F.X (F.CombinatoricsGraphNs270 j)) := by
    have hs : Function.Surjective ((AddMonoidHom.fst (convexMeasureDef_696 E.w.D F.q) (Fin F.M → convexMeasureDef_696 E.w.D F.q₁)).prod
        ((Pi.evalAddMonoidHom (fun _ : Fin F.M => convexMeasureDef_696 E.w.D F.q₁) j).comp (AddMonoidHom.snd _ _))) :=
      fun y => ⟨(y.1, fun _ => y.2), rfl⟩
    exact MatrixLinearNs1134.comp F.deriv_norm_eventually_lem (convex_measure_prop_of_surj_lem_8 _ hs)
  have h_step_hyp_62182 : MatrixLinearNs1134 (core_arithmetic_eq_lem_22754 F j) := convex_measure_eq_lem_6298 (E' := fun ω k => F.CombinatoricsGraphNs270 k ω) (artin_galois_eq_lem_3320 F j)
  have h_eq_hyp_2372 := ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_of_zmod_lem_128 E.ℛ (a := F.y) (a' := F.y) hc1 h_step_hyp_43264 h_step_hyp_43264 (fun _ _ _ => le_rfl)
    h_step_hyp_52022.2.2.2.2 h_step_hyp_4208.2.2.2.2 h_step_hyp_52022.2.2.2.2 h_step_hyp_25760 h_step_hyp_62182 1 (Or.inl rfl) h_eq_hyp_636
  have h_eq_hyp_1348 := ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_of_zmod_lem_128 E.ℛ (a := F.mvpolyPolyDef_720) (a' := F.s) hc1 h_step_hyp_17464 core_arithmetic_eq_lem_17954
    (ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs954.artin_galois_le_lem_2908 F)
    h_step_hyp_53818.2.2.2.2 matrix_eq_lem_1888.2.2.2.2 h_step_hyp_53818.2.2.2.2 h_step_hyp_25760 h_step_hyp_62182 1 (Or.inl rfl) h_eq_hyp_636
  have cardDef_120 := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs954.artin_galois_eq_lem_3924 F h_step_hyp_52022 h_step_hyp_4208 F.X F.deriv_norm_eventually_lem j
  have h_eq_hyp_8120 := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs954.artin_galois_eq_lem_3924 F h_step_hyp_52022 h_step_hyp_4208 (core_arithmetic_eq_lem_22754 F j) (artin_galois_eq_lem_3320 F j) j
  have h_eq_hyp_1870 := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs954.artin_galois_eq_lem_3924 F h_step_hyp_53818 matrix_eq_lem_1888 F.X F.deriv_norm_eventually_lem j
  have h_eq_hyp_9380 := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs954.artin_galois_eq_lem_3924 F h_step_hyp_53818 matrix_eq_lem_1888 (core_arithmetic_eq_lem_22754 F j) (artin_galois_eq_lem_3320 F j) j
  set ε := E.sc.e * E.sc.T ^ 2 with h_step_hyp_16728
  have detDef_12 : dist (artinGaloisDef_226 F (core_arithmetic_eq_lem_22754 F j)) F.Y ≤ ε := by
    show dist (E.ℛ.matrix_linear_exists_lem_470 F.y F.q (core_arithmetic_eq_lem_22754 F j) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun k => E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 k)))
      (E.ℛ.matrix_linear_exists_lem_470 F.y F.q F.X ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun k => E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 k))) ≤ ε
    rw [h_eq_hyp_8120, cardDef_120]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_eq_hyp_2372
  set u' := artinGaloisDef_480 F (core_arithmetic_eq_lem_22754 F j) with hu'
  set u := F.p ⊞₂ F.coreArithmeticDef_926 j with hu
  have coeffDef_30 : dist u' u ≤ ε := by
    show dist ((E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q (core_arithmetic_eq_lem_22754 F j) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun k => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 k))) ⊞₂
        E.ℛ.matrix_linear_exists_lem_470 F.c F.q (core_arithmetic_eq_lem_22754 F j))
      ((E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun k => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 k))) ⊞₂
        E.ℛ.matrix_linear_exists_lem_470 F.c F.q (core_arithmetic_eq_lem_22754 F j)) ≤ ε
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero, h_eq_hyp_9380, h_eq_hyp_1870]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_eq_hyp_1348
  have nb : ∀ x y : E.w.W.M.F, norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
    intro x y
    show dist (x ⊞₂ y) 0 ≤ dist x 0 + dist y 0
    calc dist (x ⊞₂ y) 0 = dist (x ⊞₂ y) (0 ⊞₂ 0) := by rw [convex_measure_eq_lem_2438]
      _ ≤ dist x 0 + dist y 0 := convex_measure_eq_lem_7224 _ _ _ _
  have h_le_hyp_8370 : E.ConvexMeasureSitesNs2 cN := hE.mono (by omega)
  have IsInfPlaceFinPlaceEqPred : ∀ (a : ConvexMeasureNs884 L), E.ArtinGaloisNs1154 F.m a F.q₁ →
      norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun i => E.ℛ.matrix_linear_exists_lem_470 a F.q₁ (F.CombinatoricsGraphNs270 i)) ≤ F.M * E.Z ^ 2 := by
    intro a ha
    refine (ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs572.sum_le_lem_1362 _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hN E h_le_hyp_8370 F.m F.q₁ a (F.CombinatoricsGraphNs270 i) ha (h_step_hyp_53298 i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set N : ℝ := ((F.M : ℝ) + 2) * E.Z ^ 2 with h_step_hyp_57466
  have hZ2 : 0 ≤ E.Z ^ 2 := sq_nonneg _
  have coreArithmeticDef_1150 : norm_integral_eq_of_measurable_lem F.Y ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E h_le_hyp_8370 F.m F.q F.y F.X h_step_hyp_52022 hUX
    have h2 : norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ≤ F.M * E.Z ^ 2 := IsInfPlaceFinPlaceEqPred F.y h_step_hyp_4208
    show norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.y F.q F.X) + norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ≤ N
    rw [h_step_hyp_57466]
    nlinarith
  have wittSubspaceDef_592 : norm_integral_eq_of_measurable_lem u' ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E h_le_hyp_8370 F.m F.q F.mvpolyPolyDef_720 (core_arithmetic_eq_lem_22754 F j) h_step_hyp_53818 h_step_hyp_62182
    have h2 := IsInfPlaceFinPlaceEqPred F.s matrix_eq_lem_1888
    have h3 := hN E h_le_hyp_8370 F.m F.q F.c (core_arithmetic_eq_lem_22754 F j) hfc h_step_hyp_62182
    have h4 := nb (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q (core_arithmetic_eq_lem_22754 F j)) (artinGaloisDef_458 F)
    show norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q (core_arithmetic_eq_lem_22754 F j) ⊞₂ artinGaloisDef_458 F) + norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.c F.q (core_arithmetic_eq_lem_22754 F j)) ≤ N
    have h2' : norm_integral_eq_of_measurable_lem (artinGaloisDef_458 F) ≤ F.M * E.Z ^ 2 := h2
    rw [h_step_hyp_57466]
    nlinarith
  have core_arithmetic_le_lem_1142 : E.S.norm_iff_lem.convex_measure_eq_lem_7024 (E.artinGaloisDef_548 u') = 0 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisHostNs.artin_galois_eq_zero_lem_230 E.S.norm_iff_lem _
  have h_eq_hyp_1548 : E.S.norm_iff_lem.convex_measure_eq_lem_7024 (E.artinGaloisDef_548 u) = 0 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisHostNs.artin_galois_eq_zero_lem_230 E.S.norm_iff_lem _
  have hL := E.S.norm_iff_lem.abs_le_lem_2274 (artinGaloisDef_226 F (core_arithmetic_eq_lem_22754 F j)) F.Y core_arithmetic_le_lem_1142
  have hR := E.S.norm_iff_lem.abs_le_lem_950 F.Y core_arithmetic_le_lem_1142 h_eq_hyp_1548
  have h_le_hyp_3500 : dist (E.artinGaloisDef_548 u') Chain2.o ≤ E.A * N := by
    refine le_trans (le_of_eq (E.S.norm_iff_lem.abs_eq_zero_lem_38 _)) ?_
    refine (FilteredRingGrading.matrix_linear_le_lem_668 E.S.norm_iff_lem.convex_measure_eq_lem_1214 _).trans ?_
    rw [convex_measure_eq_lem_6884]
    exact mul_le_mul_of_nonneg_left wittSubspaceDef_592 (NNReal.coe_nonneg _)
  have hdn : dist (E.artinGaloisDef_548 u') (E.artinGaloisDef_548 u) ≤ E.A * ε := by
    refine (AnalyticZeroFree.Field.Quantitative.ArtinGaloisHostNs.core_arithmetic_le_lem_6818 E.S.norm_iff_lem _ _).trans ?_
    rw [CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
    exact mul_le_mul_of_nonneg_left coeffDef_30 (NNReal.coe_nonneg _)
  have hε0 : 0 ≤ ε := le_trans dist_nonneg detDef_12
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have h_ne_zero_hyp_1696 : 0 < E.g.β := by
    obtain ⟨⟨_, hW'⟩, _⟩ := E.exp_eventually_lem_18
    obtain ⟨_, _, h_step_hyp_55652, _, _⟩ := hW'
    have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
    linarith [(one_le_pow₀ val_fld_5822 : (1 : ℝ) ≤ E.sc.T ^ E.matrixDef_284), h_step_hyp_55652]
  have hA : (E.A : ℝ) ≤ E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by positivity)]
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have val_fld_4070 : 0 ≤ N := by positivity
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.convex_measure_le_lem_1730
  have prop_fld_854 : N ≤ 3 * E.Z ^ κ * E.Z ^ 2 := by
    rw [h_step_hyp_57466]
    nlinarith
  have h_step_hyp_1252 : (12 : ℝ) ≤ E.Z ^ 4 := by
    have : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) this 4]
  have hfin : 4 * E.A * N * ε ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * E.A * N * ε ≤ 4 * (E.g.β * E.Z) * (3 * E.Z ^ κ * E.Z ^ 2) * (E.Z ^ (k + κ + 7))⁻¹ := by
          gcongr
      _ = 12 * E.g.β * (E.Z ^ k * E.Z ^ 4)⁻¹ := by
          field_simp
          ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
          have h4 : 12 * (E.Z ^ 4)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            exact h_step_hyp_1252
          rw [mul_inv]
          calc 12 * E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 4)⁻¹) = E.g.β * (E.Z ^ k)⁻¹ * (12 * (E.Z ^ 4)⁻¹) := by ring
            _ ≤ E.g.β * (E.Z ^ k)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left h4 (mul_nonneg h_ne_zero_hyp_1696.le (by positivity))
            _ = E.g.β * (E.Z ^ k)⁻¹ := by ring
  have key : E.S.b (artinGaloisDef_226 F (core_arithmetic_eq_lem_22754 F j)) (E.artinGaloisDef_548 u') - E.S.b F.Y (E.artinGaloisDef_548 u) ≤ 4 * E.A * N * ε := by
    have e1 : E.S.b (artinGaloisDef_226 F (core_arithmetic_eq_lem_22754 F j)) (E.artinGaloisDef_548 u') - E.S.b F.Y (E.artinGaloisDef_548 u') ≤
        2 * dist (artinGaloisDef_226 F (core_arithmetic_eq_lem_22754 F j)) F.Y * dist (E.artinGaloisDef_548 u') Chain2.o := (abs_le.mp hL).2
    have e2 : E.S.b F.Y (E.artinGaloisDef_548 u') - E.S.b F.Y (E.artinGaloisDef_548 u) ≤
        2 * norm_integral_eq_of_measurable_lem F.Y * dist (E.artinGaloisDef_548 u') (E.artinGaloisDef_548 u) := (abs_le.mp hR).2
    have t1 : 2 * dist (artinGaloisDef_226 F (core_arithmetic_eq_lem_22754 F j)) F.Y * dist (E.artinGaloisDef_548 u') Chain2.o ≤ 2 * ε * (E.A * N) := by
      gcongr
    have t2 : 2 * norm_integral_eq_of_measurable_lem F.Y * dist (E.artinGaloisDef_548 u') (E.artinGaloisDef_548 u) ≤ 2 * N * (E.A * ε) := by
      gcongr
    nlinarith
  show E.S.b (artinGaloisDef_226 F (core_arithmetic_eq_lem_22754 F j)) (E.artinGaloisDef_548 u') - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (E.artinGaloisDef_548 u)
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414

end
