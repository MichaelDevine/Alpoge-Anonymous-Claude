module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs1888CoreArithmeticInj
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ConvexMeasure.MatrixLinearNs370ModelMvpolyPolyEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs344ConeConvexMeasureEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs1050ArtinGaloisEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs2024

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_8724 (E : SchemesCurvesNs564 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q)
    (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q') (inf_place_fld_8 : ℕ) (hF : E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172) (Θ : ι → ConvexMeasureNs884 L) (s : ℝ)
    (h_mem_hyp_1824 : ∀ b, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (Θ b)) (hs : 0 ≤ s) :
    tensorLiouvilleDef_126 (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) (E.artinGaloisDef_1304 core_arithmetic_eq_lem_17920 Θ s X artinGaloisDef_1172) = s * E.logCardDef_2 κ q := by
  have hU := (ArtinDedekindLSeries.ArtinGaloisNs1888.core_arithmetic_prop_of_inj_lem_2 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF).1
  obtain ⟨hm1, h_mem_hyp_2948, -, -, -, -, -, -, h_eq_hyp_8330, -, -, -⟩ := hF
  set T : towerBound → ι → convexMeasureDef_696 E.w.D q' := fun o b => artinGaloisDef_1172 b o with h_step_hyp_60652
  set T' : towerBound → κ → convexMeasureDef_696 E.w.D q := fun o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o with h_step_hyp_27412
  have hUp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T T') := hU
  have hUT : MatrixLinearNs1134 T := MatrixLinearNs1134.computable_eq_lem_10 hUp
  have hUT' : MatrixLinearNs1134 T' := MatrixLinearNs1134.snd hUp
  have h_step_hyp_39754 : ∀ b, MatrixLinearNs1134 (artinGaloisDef_1172 b) := fun b => MatrixLinearNs1134.mvpoly_poly_eq_lem hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_mem_hyp_2948.trans E.prop_fld_2272
  have h_step_hyp_36928 : ∀ b, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_mem_hyp_1824 b⟩
  have h_step_hyp_45836 : ∀ b, ConvexMeasureConeNs2 T (E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) := by
    intro b g hg
    refine E.ℛ.fix (artinGaloisDef_1172 b) (h_step_hyp_36928 b) h_eq_hyp_8330 (h_step_hyp_39754 b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have h_step_hyp_2404 : ConvexMeasureConeNs2 T (core_arithmetic_prop_lem_1546 Finset.univ fun b => E.A • E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) :=
    (closed_abs_eq_lem_2 T).1.core_arithmetic_prop_lem_1546 fun b _ => (closed_abs_eq_lem_2 T).1.smul _ _ (h_step_hyp_45836 b)
  have hloc : Loc T' := hUT'.1
  have h_mem_hyp_3406 : ConvexMeasureConeNs2 T' (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := convex_measure_eq_lem_6708 hloc
  have hN : ConvexMeasureConeNs14 (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := convex_measure_eq_lem_3042 hloc
  haveI := E.w.toExt.artin_galois_eq_lem_1964
  have h0 : tensorLiouvilleDef_126 (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) (core_arithmetic_prop_lem_1546 Finset.univ fun b => E.A • E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) = 0 :=
    convex_measure_eq_zero_lem_192 (MatrixLinearNs1134.mvpoly_poly_val_le_lem hUp).symm hN h_mem_hyp_3406 h_step_hyp_2404
  have hn : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ^ 2 = E.logCardDef_2 κ q := by
    rw [show E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 = IsMvpolyPolyIdealEqZeroPred12 E.w.W T' from rfl, log_card_eq_lem_40 E T' hUT', logCardDef_2, Fintype.card_fun,
      Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have hu : E.artinGaloisDef_1304 core_arithmetic_eq_lem_17920 Θ s X artinGaloisDef_1172 =
      s.toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun b => E.A • E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) := by
    rw [artinGaloisDef_1304, convex_measure_eq_lem_5090]
  rw [hu, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344.tendsto_exists_lem_58, h0, hn, Real.coe_toNNReal _ hs, add_zero]

theorem sum_le_lem_4 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ inf_place_fld_8 k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ (r : ℕ) (Θ : ι → ConvexMeasureNs884 L) (s : ℝ), (∀ b, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (Θ b)) → (∀ b, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.SchemesCurvesNs40 m r q → E.SchemesCurvesNs40 m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → ArtinGaloisNs950 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → core_arithmetic_eq_lem_17920 k = core_arithmetic_eq_lem_17920 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      s * E.logCardDef_2 κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) (E.S.nu_2 (E.artinGaloisDef_1304 core_arithmetic_eq_lem_17920 Θ s X artinGaloisDef_1172)) := by

  intro inf_place_fld_8 k
  refine ⟨0, 0, ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF r Θ s h_mem_hyp_1824 h_step_hyp_33862 hS hS' hr hΘ hsA hβ f hf hd
  have hb := (E.S.norm_iff_lem.convex_measure_eq_zero_lem_526 (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) (E.artinGaloisDef_1304 core_arithmetic_eq_lem_17920 Θ s X artinGaloisDef_1172)).1
  have hloc : Loc (fun o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o) :=
    (ArtinDedekindLSeries.ArtinGaloisNs1888.core_arithmetic_prop_of_inj_lem_2 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF).1.1.comp Prod.snd
  have hN : ConvexMeasureConeNs14 (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := convex_measure_eq_lem_3042 hloc
  have hm := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370.ArtinGaloisNs1050.artin_galois_eq_zero_lem_352 E.w.toExt hN
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  rw [ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370.ArtinGaloisNs1050.artin_galois_eq_lem_1116 E.w.toExt hm,
    artin_galois_eq_lem_8724 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF Θ s h_mem_hyp_1824 (by linarith)] at hb
  have hz : (0 : ℝ) < E.Z := by linarith [E.prop_fld_1142]
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs2024

end
