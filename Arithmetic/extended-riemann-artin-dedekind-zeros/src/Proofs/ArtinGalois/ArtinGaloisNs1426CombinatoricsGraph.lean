module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sum534
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs1888CoreArithmeticInj
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.SchemesCurvesNs564SumMem1200
public import Proofs.ArtinGalois.ArtinGaloisNs1050ArtinGaloisEq
public import Proofs.ArtinGalois.QuantitativeZmodEventually12
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs230LogCardLe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs2024.ArtinGaloisNs1426

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem combinatoricsGraphDef : ∀ inf_place_fld_8 : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ (Θ : ι → ConvexMeasureNs884 L) (s : ℝ≥0), (∀ b, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (Θ b)) → s ≤ 1 →
    ∀ f : κ → ArtinGaloisNs950 L, (∀ b τ j, SchemesCurvesNs564.sumDef_534 core_arithmetic_eq_lem_17920 f b τ j ≤ m) →
      (E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172 ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0 ∧
      norm_integral_eq_of_measurable_lem (E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172 ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ≤ E.Z ^ (inf_place_fld_8 + 2) ∧
      (E.artinGaloisDef_332 Θ (fun _ => q') artinGaloisDef_1172 ⊞₂ s • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0 ∧
      norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 Θ (fun _ => q') artinGaloisDef_1172 ⊞₂ s • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ≤ E.Z ^ (inf_place_fld_8 + 2) := by
  intro inf_place_fld_8
  obtain ⟨cn, hn⟩ := card_le_lem_878 (L := L) inf_place_fld_8
  refine ⟨cn, ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF Θ s h_mem_hyp_1824 hs1 f h_eq_hyp_4536
  have hU := (ArtinDedekindLSeries.ArtinGaloisNs1888.core_arithmetic_prop_of_inj_lem_2 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF).1
  obtain ⟨hm1, h_mem_hyp_2948, -, h_le_hyp_12378, -, h_step_hyp_8414, -, -, h_eq_hyp_8330, -, -, -⟩ := id hF
  have hUp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o b => artinGaloisDef_1172 b o) (fun o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o)) := hU
  have hUT := MatrixLinearNs1134.computable_eq_lem_10 hUp
  have hUT' := MatrixLinearNs1134.snd hUp
  have h_step_hyp_39754 : ∀ b, MatrixLinearNs1134 (artinGaloisDef_1172 b) := fun b => MatrixLinearNs1134.mvpoly_poly_eq_lem hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_mem_hyp_2948.trans E.prop_fld_2272
  have h_step_hyp_23102 : ∀ b, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (SchemesCurvesNs564.sumDef_534 core_arithmetic_eq_lem_17920 f b)) q' := fun b =>
    artin_galois_prop_lem_2568 (E := E) (SchemesCurvesNs564.sumDef_534 core_arithmetic_eq_lem_17920 f b) (h_eq_hyp_4536 b) hm1 hmn h_mem_hyp_2948 h_eq_hyp_8330
  have h_step_hyp_44922 : ∀ b, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (E.IsSubmoduleIffPred (SchemesCurvesNs564.sumDef_534 core_arithmetic_eq_lem_17920 f b)) := fun b =>
    ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (h_step_hyp_23102 b).2.2.2.1⟩
  have h_exp_le_hyp_2 : ∀ b, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_mem_hyp_1824 b⟩
  have hloc : Loc (fun o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o) := hUT'.1
  have h_mem_hyp_2742 : ConvexMeasureConeNs14 (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := convex_measure_eq_lem_3042 hloc
  have hNB : ConvexMeasureConeNs14 (E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172) :=
    AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2768.artin_galois_prop_lem_1354 E.w Finset.univ _ fun b => E.ℛ.coreArithmeticDef_824 (artinGaloisDef_1172 b) (h_step_hyp_44922 b) h_eq_hyp_8330 (h_step_hyp_39754 b)
  have h_step_hyp_6686 : ConvexMeasureConeNs14 (E.artinGaloisDef_332 Θ (fun _ => q') artinGaloisDef_1172) :=
    AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2768.artin_galois_prop_lem_1354 E.w Finset.univ _ fun b => E.ℛ.coreArithmeticDef_824 (artinGaloisDef_1172 b) (h_exp_le_hyp_2 b) h_eq_hyp_8330 (h_step_hyp_39754 b)
  have h_le_hyp_14552 := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370.ArtinGaloisNs1050.artin_galois_eq_zero_lem_352 E.w.toExt h_mem_hyp_2742
  have h_abs_le_hyp_60 := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370.ArtinGaloisNs1050.artin_galois_eq_zero_lem_352 E.w.toExt hNB
  have h_le_hyp_6188 := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370.ArtinGaloisNs1050.artin_galois_eq_zero_lem_352 E.w.toExt h_step_hyp_6686
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_lt_hyp_1880 : (1 : ℝ) ≤ E.Z ^ inf_place_fld_8 := one_le_pow₀ val_fld_588
  have h_step_hyp_28282 : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ^ 2 = E.logCardDef_2 κ q := by
    rw [show E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 = IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o) from rfl,
      log_card_eq_lem_40 E _ hUT', SchemesCurvesNs564.logCardDef_2, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have h_mem_hyp_3406 : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ≤ E.Z ^ inf_place_fld_8 := by
    have h2 : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ^ 2 ≤ (E.Z ^ inf_place_fld_8) ^ 2 := by
      rw [h_step_hyp_28282]; nlinarith
    nlinarith
  have h_step_hyp_328 : norm_integral_eq_of_measurable_lem (s • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ≤ E.Z ^ inf_place_fld_8 := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := convex_measure_eq_zero_lem_728 _
    calc (s : ℝ) * norm_integral_eq_of_measurable_lem (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ≤ 1 * norm_integral_eq_of_measurable_lem (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) h0
      _ ≤ E.Z ^ inf_place_fld_8 := by rw [one_mul]; exact h_mem_hyp_3406
  have hnB : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172) ≤ E.Z ^ (inf_place_fld_8 + 1) :=
    hn E hE m (fun b => E.IsSubmoduleIffPred (SchemesCurvesNs564.sumDef_534 core_arithmetic_eq_lem_17920 f b)) (fun _ => q') artinGaloisDef_1172 h_le_hyp_12378 h_step_hyp_23102 h_step_hyp_39754
  have h_le_hyp_1174 : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 Θ (fun _ => q') artinGaloisDef_1172) ≤ E.Z ^ (inf_place_fld_8 + 1) :=
    hn E hE m Θ (fun _ => q') artinGaloisDef_1172 h_le_hyp_12378 (fun b => ⟨hm1, hmn, h_mem_hyp_2948, h_mem_hyp_1824 b, h_eq_hyp_8330⟩) h_step_hyp_39754
  have hsum : E.Z ^ (inf_place_fld_8 + 1) + E.Z ^ inf_place_fld_8 ≤ E.Z ^ (inf_place_fld_8 + 2) := by
    have e : E.Z ^ (inf_place_fld_8 + 2) - (E.Z ^ (inf_place_fld_8 + 1) + E.Z ^ inf_place_fld_8) = E.Z ^ inf_place_fld_8 * (E.Z * (E.Z - 1) - 1) := by ring
    have h_le_hyp_11280 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
    have : 0 ≤ E.Z ^ inf_place_fld_8 * (E.Z * (E.Z - 1) - 1) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_abs_le_hyp_60, h_le_hyp_14552, add_zero]
  · exact (AnalyticZeroFree.CombinatoricsGraphNs230.combinatorics_graph_le_lem_520 _ _).trans ((add_le_add hnB h_mem_hyp_3406).trans hsum)
  · rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, h_le_hyp_6188, h_le_hyp_14552, mul_zero, add_zero]
  · exact (AnalyticZeroFree.CombinatoricsGraphNs230.combinatorics_graph_le_lem_520 _ _).trans ((add_le_add h_le_hyp_1174 h_step_hyp_328).trans hsum)

end ArtinDedekindLSeries.ArtinGaloisNs2024.ArtinGaloisNs1426

end
