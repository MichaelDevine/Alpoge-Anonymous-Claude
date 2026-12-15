module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs582SumLe600
public import Proofs.ArtinGalois.ArtinGaloisNs1888CoreArithmeticInj
public import Proofs.ArtinGalois.ArtinGaloisNs2634ArtinGaloisLe
public import Proofs.ArtinGalois.SchemesCurvesNs564LogCardLe
public import Proofs.ArtinGalois.SchemesCurvesNs564SumMem1200
public import Proofs.ArtinGalois.ArtinGaloisNs1426CombinatoricsGraph
public import Proofs.ArtinGalois.ArtinGaloisHostNsHostArtinGaloisEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs2024

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2056 {ι κ : Type} [Fintype κ] [DecidableEq ι] (core_arithmetic_eq_lem_17920 : κ → ι) (f : κ → ArtinGaloisNs950 L) (m : ℕ)
    (hf : ∀ k τ j, f k τ j ≤ m)
    (hd : ∀ k k', k ≠ k' → core_arithmetic_eq_lem_17920 k = core_arithmetic_eq_lem_17920 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (b : ι) (τ) (j) :
    SchemesCurvesNs564.sumDef_534 core_arithmetic_eq_lem_17920 f b τ j ≤ m := by
  unfold SchemesCurvesNs564.sumDef_534
  by_cases h : ∃ k₀ ∈ Finset.univ.filter (fun k => core_arithmetic_eq_lem_17920 k = b), f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, coeff_ne_zero_of_val_lem⟩ := h
    rw [Finset.sum_eq_single_of_mem k₀ hk₀ (fun k hk h_le_hyp_916 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk₀
      exact hd k₀ k (Ne.symm h_le_hyp_916) (hk₀.trans hk.symm) τ j coeff_ne_zero_of_val_lem)]
    exact hf k₀ τ j
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem IsAbsPropPred (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ inf_place_fld_8 k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ (r : ℕ) (Θ : ι → ConvexMeasureNs884 L) (s : ℝ), (∀ b, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (Θ b)) → (∀ b, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.SchemesCurvesNs40 m r q → E.SchemesCurvesNs40 m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → ArtinGaloisNs950 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → core_arithmetic_eq_lem_17920 k = core_arithmetic_eq_lem_17920 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      E.S.b (core_arithmetic_prop_lem_1546 Finset.univ (fun k₁ => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k₁)) q (X k₁)) ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)
            (E.S.nu_2 (E.artinGaloisDef_1304 core_arithmetic_eq_lem_17920 Θ s X artinGaloisDef_1172)) ≤
          ∑ b, (E.A : ℝ) * sumDef_566 m (Θ b) + s * E.logCardDef_2 κ q + E.g.β * (E.Z ^ k)⁻¹ := by
  intro inf_place_fld_8 k
  obtain ⟨c₁, h₁⟩ := ArtinDedekindLSeries.ArtinGaloisNs212.IsInjProdExistsPred hH inf_place_fld_8 (k + inf_place_fld_8 + 5)
  obtain ⟨matrix_linear_eq_lem_2250, hu⟩ := artin_galois_eq_zero_lem_562 (L := L) (inf_place_fld_8 + 2) (k + 2)
  obtain ⟨km, cm, hm⟩ := log_card_le_lem_266 (L := L) inf_place_fld_8 (k + 3)
  obtain ⟨cs, h_coeff_eq_hyp_48⟩ := ArtinDedekindLSeries.ArtinGaloisNs2024.ArtinGaloisNs1426.combinatoricsGraphDef (L := L) inf_place_fld_8
  refine ⟨km, max (max c₁ matrix_linear_eq_lem_2250) (max cm cs), ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF r Θ s h_mem_hyp_1824 h_step_hyp_33862 hS hS' hr hΘ hsA hβ f hf hd
  have h_step_hyp_23638 := hE.mono (le_trans (le_max_left c₁ matrix_linear_eq_lem_2250) (le_max_left _ _))
  have h_step_hyp_57612 := hE.mono (le_trans (le_max_right c₁ matrix_linear_eq_lem_2250) (le_max_left _ _))
  have h_le_hyp_2016 := hE.mono (le_trans (le_max_left cm cs) (le_max_right _ _))
  have h_step_hyp_53932 := hE.mono (le_trans (le_max_right cm cs) (le_max_right _ _))
  have h_eq_hyp_8148 := (ArtinDedekindLSeries.ArtinGaloisNs1888.core_arithmetic_prop_of_inj_lem_2 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF).1
  obtain ⟨hm1, h_mem_hyp_2948, -, h_le_hyp_12378, -, h_step_hyp_8414, -, -, h_eq_hyp_8330, -, -, h_le_hyp_8332⟩ := id hF
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [SchemesCurvesNs564.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)]
  have h_ne_zero_hyp_1368 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := h_ne_zero_hyp_1696.le.trans hβ
  set s' : ℝ≥0 := (s / E.A).toNNReal with h_step_hyp_54130
  have h_le_hyp_8820 : s' ≤ 1 := by
    rw [h_step_hyp_54130, Real.toNNReal_le_one]
    exact (div_le_one h_ne_zero_hyp_1368).2 hsA
  have h_le_hyp_2702 : (E.A : ℝ) * (s' : ℝ) = s := by
    rw [h_step_hyp_54130, Real.coe_toNNReal _ (div_nonneg hs0 h_ne_zero_hyp_1368.le)]
    field_simp
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_mem_hyp_2948.trans E.prop_fld_2272
  have h_eq_hyp_4536 := artin_galois_le_lem_2056 core_arithmetic_eq_lem_17920 f m hf hd
  obtain ⟨h_mem_hyp_2608, h_step_hyp_32994, hu0, h_nat_deg_hyp_74⟩ := h_coeff_eq_hyp_48 E h_step_hyp_53932 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF Θ s' h_mem_hyp_1824 h_le_hyp_8820 f h_eq_hyp_4536
  have hU : E.artinGaloisDef_1304 core_arithmetic_eq_lem_17920 Θ s X artinGaloisDef_1172 = E.A • (E.artinGaloisDef_332 Θ (fun _ => q') artinGaloisDef_1172 ⊞₂ s' • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := by
    have hc : E.A * s' = s.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, h_le_hyp_2702, Real.coe_toNNReal _ hs0]
    rw [SchemesCurvesNs564.artinGaloisDef_1304, SchemesCurvesNs564.artinGaloisDef_332, CoreArithmeticNs3666.convex_measure_eq_lem_5054, AnalyticZeroFree.convex_measure_eq_lem_336, smul_smul, hc]
  rw [hU]
  set Y := core_arithmetic_prop_lem_1546 Finset.univ (fun k₁ => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k₁)) q (X k₁)) ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 with h_step_hyp_54166
  set Y' := E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172 ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 with h_step_hyp_51092
  set u' := E.artinGaloisDef_332 Θ (fun _ => q') artinGaloisDef_1172 ⊞₂ s' • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 with h_step_hyp_59188
  have hM : dist Y Y' ≤ (E.Z ^ (k + inf_place_fld_8 + 5))⁻¹ := h₁ E h_step_hyp_23638 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF f hf hd
  have hlip := E.S.norm_iff_lem.abs_le_lem_2274 Y Y' (AnalyticZeroFree.Field.Quantitative.ArtinGaloisHostNs.artin_galois_eq_zero_lem_230 E.S.norm_iff_lem (E.A • u'))
  have h_eq_hyp_7488 : E.S.b Y (E.S.nu_2 (E.A • u')) - E.S.b Y' (E.S.nu_2 (E.A • u')) ≤
      2 * dist Y Y' * dist (E.S.nu_2 (E.A • u')) Chain2.o := (abs_le.mp hlip).2
  have h_eq_hyp_8354 : (E.A • u').integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [FilteredRingGrading.integral_le_lem_12, hu0, mul_zero]
  have hno : dist (E.S.nu_2 (E.A • u')) Chain2.o = E.A * norm_integral_eq_of_measurable_lem u' := by
    have h := E.S.norm_iff_lem.abs_eq_zero_lem_38 (E.A • u')
    rw [core_arithmetic_eq_zero_lem_808 h_eq_hyp_8354, CoreArithmeticNs3666.convex_measure_eq_lem_6884] at h
    exact h
  have mvpoly_poly_ideal_exists_lem_42 : E.S.b Y' (E.S.nu_2 (E.A • u')) ≤ E.A * tensorLiouvilleDef_126 (E.S.zmodZmodDef Y') (E.S.zmodZmodDef u') + E.g.β * (E.Z ^ (k + 2))⁻¹ :=
    hu E h_step_hyp_57612 Y' u' h_mem_hyp_2608 hu0 h_step_hyp_32994
  have hΓ : Real.log (Fintype.card (κ → convexMeasureDef_696 E.w.D q)) = E.logCardDef_2 κ q := by
    rw [SchemesCurvesNs564.logCardDef_2, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have h_step_hyp_23102 : ∀ b, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (SchemesCurvesNs564.sumDef_534 core_arithmetic_eq_lem_17920 f b)) q' := fun b =>
    artin_galois_prop_lem_2568 (E := E) (SchemesCurvesNs564.sumDef_534 core_arithmetic_eq_lem_17920 f b) (h_eq_hyp_4536 b) hm1 hmn h_mem_hyp_2948 h_eq_hyp_8330
  have h_step_hyp_2598 : ∀ b, E.ArtinGaloisNs1154 m (Θ b) q' := fun b => ⟨hm1, hmn, h_mem_hyp_2948, h_mem_hyp_1824 b, h_eq_hyp_8330⟩
  have h_log_hyp_472 : Real.log (Fintype.card (κ → convexMeasureDef_696 E.w.D q)) ≤ E.Z ^ inf_place_fld_8 := by rw [hΓ]; exact h_step_hyp_8414
  have hmono : tensorLiouvilleDef_126 (E.S.zmodZmodDef Y') (E.S.zmodZmodDef u') ≤
      ∑ b, sumDef_566 m (Θ b) + (s' : ℝ) * E.logCardDef_2 κ q + (E.Z ^ (k + 3))⁻¹ := by
    rw [← hΓ]
    exact hm E h_le_hyp_2016 m r (fun b => E.IsSubmoduleIffPred (SchemesCurvesNs564.sumDef_534 core_arithmetic_eq_lem_17920 f b)) Θ (fun _ => q') artinGaloisDef_1172
      (fun o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o) s' h_le_hyp_12378 hr h_log_hyp_472 h_le_hyp_8820 h_step_hyp_23102 h_step_hyp_2598 h_step_hyp_33862 (fun _ => hS')
      (fun _ => h_le_hyp_8332) h_eq_hyp_8148
  have matrix_linear_eq_lem_8390 : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg h_diff_hyp.le _)
  have hZne : E.Z ≠ 0 := h_diff_hyp.ne'
  have e1 : E.Z ^ (inf_place_fld_8 + 2) * E.Z * (E.Z ^ (k + inf_place_fld_8 + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + inf_place_fld_8 + 5 = (k + 2) + (inf_place_fld_8 + 2) + 1 by ring, pow_add, pow_add, pow_one]
    field_simp <;> ring
  have e2 : E.Z * (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + 3 = (k + 2) + 1 by ring, pow_succ]
    field_simp <;> ring
  have matrix_linear_eq_lem_9940 : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.prop_fld_1142]
    rw [pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _ matrix_linear_eq_lem_8390
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact hZ2
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have h_eq_hyp_2426 : dist (E.S.nu_2 (E.A • u')) Chain2.o ≤ E.A * E.Z ^ (inf_place_fld_8 + 2) := by
    rw [hno]
    exact mul_le_mul_of_nonneg_left h_nat_deg_hyp_74 h_ne_zero_hyp_1368.le
  have mvpoly_poly_tot_deg_le_lem_206 : 2 * dist Y Y' * dist (E.S.nu_2 (E.A • u')) Chain2.o ≤ 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have h := mul_le_mul hM h_eq_hyp_2426 dist_nonneg (inv_nonneg.2 (pow_nonneg h_diff_hyp.le _))
    have h' : (E.Z ^ (k + inf_place_fld_8 + 5))⁻¹ * (E.A * E.Z ^ (inf_place_fld_8 + 2)) = E.g.β * (E.Z ^ (k + 2))⁻¹ := by
      rw [hA, ← e1]
      ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans h'.le) (by norm_num)
  have h_le_hyp_10900 : (E.A : ℝ) * tensorLiouvilleDef_126 (E.S.zmodZmodDef Y') (E.S.zmodZmodDef u') ≤
      ∑ b, (E.A : ℝ) * sumDef_566 m (Θ b) + s * E.logCardDef_2 κ q + E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    calc (E.A : ℝ) * tensorLiouvilleDef_126 (E.S.zmodZmodDef Y') (E.S.zmodZmodDef u') ≤
          (E.A : ℝ) * (∑ b, sumDef_566 m (Θ b) + (s' : ℝ) * E.logCardDef_2 κ q + (E.Z ^ (k + 3))⁻¹) :=
          mul_le_mul_of_nonneg_left hmono h_ne_zero_hyp_1368.le
      _ = ∑ b, (E.A : ℝ) * sumDef_566 m (Θ b) + ((E.A : ℝ) * (s' : ℝ)) * E.logCardDef_2 κ q +
          E.g.β * (E.Z * (E.Z ^ (k + 3))⁻¹) := by
          rw [mul_add, mul_add, Finset.mul_sum, hA]
          ring
      _ = _ := by rw [h_le_hyp_2702, e2]
  have h4 : 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) = E.g.β * (4 * (E.Z ^ (k + 2))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 h_ne_zero_hyp_1696.le
  linarith [h_eq_hyp_7488, mvpoly_poly_tot_deg_le_lem_206, mvpoly_poly_ideal_exists_lem_42, h_le_hyp_10900, h4]

end ArtinDedekindLSeries.ArtinGaloisNs2024

end
