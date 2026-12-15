module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ArtinGalois.ArtinGaloisNs1888CoreArithmeticInj
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs1050ArtinGaloisEq
public import Proofs.ArtinGalois.QuantitativeHostArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs3054ArtinGaloisLe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1888.ArtinGaloisNs1998

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem combinatoricsGraphDef : ∀ inf_place_fld_8 : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ (Θ : ι → ConvexMeasureNs884 L) (s : ℝ), (∀ b, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (Θ b)) → s ≤ E.A →
    ∀ (a : ConvexMeasureNs884 L) (k₁ : κ), E.ArtinGaloisNs1154 m a q →
      (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁)).integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q (X k₁)) ≤ E.Z ^ (inf_place_fld_8 + 2) ∧
      (E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁)).integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁)) ≤ E.Z ^ (inf_place_fld_8 + 2) ∧
      (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
          (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0 ∧
      norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
              (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ≤ E.Z ^ (inf_place_fld_8 + 2) := by
  intro inf_place_fld_8
  obtain ⟨c1, h1⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.artin_galois_le_lem_2974 (L := L)
  refine ⟨c1, ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF Θ s h_mem_hyp_1824 hsA a k₁ h_eq_hyp_5914
  have h_ne_zero_hyp_400 := ArtinDedekindLSeries.ArtinGaloisNs1888.core_arithmetic_prop_of_inj_lem_2 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF
  obtain ⟨hm1, h_mem_hyp_2948, hU, hι, -, h_le_hyp_4384, -, h_le_hyp_10526, h_step_hyp_57378, -, -, -⟩ := hF
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ val_fld_5822) E.exp_eventually_lem_18.1.2.2.2.1
  have h_ne_zero_hyp_1368 : (0 : ℝ) < (E.A : ℝ) := by
    rw [SchemesCurvesNs564.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) h_diff_hyp.le)]
    exact mul_pos (by linarith) h_diff_hyp
  have hUX : MatrixLinearNs1134 (fun o k => X k o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun o k => X k o) (E' := fun o b => artinGaloisDef_1172 b o) hU
  have h_step_hyp_22230 : MatrixLinearNs1134 (fun o b => artinGaloisDef_1172 b o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun o k => X k o) (E' := fun o b => artinGaloisDef_1172 b o) hU
  have h_step_hyp_7792 : MatrixLinearNs1134 (X k₁) := (convex_measure_iff_lem_316.mp hUX).1 k₁
  have h_le_hyp_11880 : ∀ b, MatrixLinearNs1134 (artinGaloisDef_1172 b) := (convex_measure_iff_lem_316.mp h_step_hyp_22230).1
  have h_mem_hyp_3324 : MatrixLinearNs1134 (fun o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun o b => artinGaloisDef_1172 b o) (E' := fun o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o) h_ne_zero_hyp_400.1
  have hn : m ≤ E.sc.n := h_eq_hyp_5914.2.1
  have h_step_hyp_35408 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨hm1, hn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_eq_hyp_5914.2.2.2.1⟩
  have h_exp_le_hyp_2 : ∀ b, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (Θ b) := fun b => ⟨hm1, hn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_mem_hyp_1824 b⟩
  have h_step_hyp_18252 : E.ArtinGaloisNs1154 m (Θ (core_arithmetic_eq_lem_17920 k₁)) q := ⟨hm1, hn, h_mem_hyp_2948, h_mem_hyp_1824 _, h_le_hyp_10526⟩
  have h_step_hyp_56374 : ∀ {x : E.w.W.M.F}, ConvexMeasureConeNs14 x → x.integrable_integral_eq_of_tendsto_lem = 0 := fun hx =>
    ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs2370.ArtinGaloisNs1050.artin_galois_eq_zero_lem_352 E.w.toExt hx
  have h_step_hyp_16176 : ∀ {a' : ConvexMeasureNs884 L} {q₀ : ℕ} [NeZero q₀] {Y : towerBound → convexMeasureDef_696 E.w.D q₀}, E.ArtinGaloisNs1154 m a' q₀ → MatrixLinearNs1134 Y →
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a' q₀ Y) ≤ E.Z := by
    intro a' q₀ _ Y hf hY
    have h := h1 E hE m q₀ a' Y hf hY
    nlinarith [h, h_diff_hyp, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (E.ℛ.matrix_linear_exists_lem_470 a' q₀ Y)]
  have h_prod_le_hyp_14 : E.Z ≤ E.Z ^ (inf_place_fld_8 + 2) := le_self_pow₀ val_fld_588 (by omega)
  have core_arithmetic_eq_lem_1284 : (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal']
    exact max_le ((div_le_one h_ne_zero_hyp_1368).2 hsA) zero_le_one
  have h_eq_zero_hyp_138 : (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0 := AnalyticZeroFree.combinatorics_graph_eq_zero_lem_344 E.w.W h_mem_hyp_3324.1
  have h_step_hyp_43028 : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ≤ E.Z ^ inf_place_fld_8 := by
    have h := ArtinDedekindLSeries.SchemesCurvesNs564.log_card_eq_lem_40 E (fun o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o) h_mem_hyp_3324
    have hcard : Real.log (Fintype.card (κ → convexMeasureDef_696 E.w.D q)) = E.logCardDef_2 κ q := by
      rw [ArtinDedekindLSeries.SchemesCurvesNs564.logCardDef_2]
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    have h' : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ^ 2 ≤ E.Z ^ inf_place_fld_8 := by
      have e : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ^ 2 = E.logCardDef_2 κ q := h.trans hcard
      rw [e]; exact h_le_hyp_4384
    have h_le_hyp_11464 : (1 : ℝ) ≤ E.Z ^ inf_place_fld_8 := one_le_pow₀ val_fld_588
    nlinarith [h', PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)]
  have artin_galois_exists_lem_376 : (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b))).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [AnalyticZeroFree.Field.Quantitative.artin_galois_eq_zero_lem_582 (h := E.w.toConvexMeasureReductionNs)]
    exact Finset.sum_eq_zero fun b _ => h_step_hyp_56374 (E.ℛ.coreArithmeticDef_824 (artinGaloisDef_1172 b) (h_exp_le_hyp_2 b) h_step_hyp_57378 (h_le_hyp_11880 b))
  have core_arithmetic_prop_lem_3428 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b))) ≤
      (Fintype.card ι : ℝ) * E.Z := by
    calc norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)))
          ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ core_arithmetic_eq_lem_17920 k₁), norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) :=
          AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3054.sum_le_lem_1500 E.w _ _
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ core_arithmetic_eq_lem_17920 k₁), E.Z :=
          Finset.sum_le_sum fun b _ => h_step_hyp_16176 ⟨hm1, hn, h_mem_hyp_2948, h_mem_hyp_1824 b, h_step_hyp_57378⟩ (h_le_hyp_11880 b)
      _ = ((Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁).card : ℝ) * E.Z := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * E.Z := by
          refine mul_le_mul_of_nonneg_right ?_ h_diff_hyp.le
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  refine ⟨h_step_hyp_56374 (E.ℛ.coreArithmeticDef_824 (X k₁) h_step_hyp_35408 h_le_hyp_10526 h_step_hyp_7792), (h_step_hyp_16176 h_eq_hyp_5914 h_step_hyp_7792).trans h_prod_le_hyp_14,
    h_step_hyp_56374 (E.ℛ.coreArithmeticDef_824 (X k₁) (h_exp_le_hyp_2 _) h_le_hyp_10526 h_step_hyp_7792), (h_step_hyp_16176 h_step_hyp_18252 h_step_hyp_7792).trans h_prod_le_hyp_14, ?_, ?_⟩
  · rw [PlacedTensorLiouville.FilteredRingGrading.convex_measure_eq_lem_1062, PlacedTensorLiouville.FilteredRingGrading.integral_le_lem_12, artin_galois_exists_lem_376, h_eq_zero_hyp_138]
    simp
  · have polynomial_rings_eq_of_mvpoly_poly_lem_560 : norm_integral_eq_of_measurable_lem ((s / (E.A : ℝ)).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ≤ E.Z ^ inf_place_fld_8 := by
      rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_6884]
      calc (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ≤ 1 * E.Z ^ inf_place_fld_8 :=
            mul_le_mul core_arithmetic_eq_lem_1284 h_step_hyp_43028 (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) zero_le_one
        _ = E.Z ^ inf_place_fld_8 := one_mul _
    have h_eq_hyp_6180 : ∀ x y : E.w.W.M.F, norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
      intro x y
      have h := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 x y 0 0
      rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852] at h
      exact h
    have h_step_hyp_33202 : E.Z + 1 ≤ E.Z * E.Z := by nlinarith [E.prop_fld_1142]
    have deriv_coeff_nat_deg_le_lem_6 : E.Z ^ (inf_place_fld_8 + 2) = E.Z ^ inf_place_fld_8 * (E.Z * E.Z) := by ring
    have hP0 : (0 : ℝ) ≤ E.Z ^ inf_place_fld_8 := pow_nonneg h_diff_hyp.le _
    calc _ ≤ _ := h_eq_hyp_6180 _ _
      _ ≤ (Fintype.card ι : ℝ) * E.Z + E.Z ^ inf_place_fld_8 := add_le_add core_arithmetic_prop_lem_3428 polynomial_rings_eq_of_mvpoly_poly_lem_560
      _ ≤ E.Z ^ inf_place_fld_8 * E.Z + E.Z ^ inf_place_fld_8 := by nlinarith [hι, h_diff_hyp]
      _ = E.Z ^ inf_place_fld_8 * (E.Z + 1) := by ring
      _ ≤ E.Z ^ inf_place_fld_8 * (E.Z * E.Z) := mul_le_mul_of_nonneg_left h_step_hyp_33202 hP0
      _ = E.Z ^ (inf_place_fld_8 + 2) := deriv_coeff_nat_deg_le_lem_6.symm

end ArtinDedekindLSeries.ArtinGaloisNs1888.ArtinGaloisNs1998

end
