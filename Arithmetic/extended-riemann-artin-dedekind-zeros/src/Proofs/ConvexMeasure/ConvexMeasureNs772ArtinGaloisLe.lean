module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs772
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2544 (E : SchemesCurvesNs564 L) (y : E.w.W.M.F) : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef y) = norm_integral_eq_of_measurable_lem y :=
  (AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_eq_lem_1674 E.S.res y).2

theorem artin_galois_prop_lem_1626 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    [∀ z, NeZero (q z)] {X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)} (h : E.IsArtinGaloisPropPred54 X) (z : ι) : MatrixLinearNs1134 (X z) :=
  (convex_measure_iff_lem_316.mp h).1 z

theorem card_le_lem_60 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → ConvexMeasureNs884 L) (q : ι → ℕ) [∀ z, NeZero (q z)]
      (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ z, E.ArtinGaloisNs1154 m (a z) (q z)) →
      E.IsArtinGaloisPropPred54 X → norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
  intro κ
  obtain ⟨c, hc⟩ := card_le_lem_878 (L := L) κ
  refine ⟨c, fun E hE ι _ _ m a q _ X hcard h_eq_hyp_5914 hX => ?_⟩
  have h1 := hc E hE m a q X hcard h_eq_hyp_5914 (artin_galois_prop_lem_1626 E hX)
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  rw [artin_galois_le_lem_2544]
  have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 a q X) := dist_nonneg
  calc norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 a q X) ^ 2 ≤ (E.Z ^ (κ + 1)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = E.Z ^ (2 * κ + 2) := by rw [← pow_mul]; ring_nf
    _ ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ IsConvexMeasureExistsPred82 (by omega)

theorem convex_measure_le_lem_3260 (E : SchemesCurvesNs564 L) {q : ℕ} [NeZero q] (X : towerBound → convexMeasureDef_696 E.w.D q) (hX : MatrixLinearNs1134 X)
    (hq : q ≤ E.top) : norm_integral_eq_of_measurable_lem (E.S.CoreArithmeticNs2796 X) ^ 2 ≤ E.Z ^ 8 := by
  show norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W X)) ^ 2 ≤ E.Z ^ 8
  rw [artin_galois_le_lem_2544, log_card_eq_lem_40 E X hX]
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_step_hyp_29356 : 5 ≤ E.P := E.core_arithmetic_le_lem_6742
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast (by omega : 1 < E.P)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Fintype.card (convexMeasureDef_696 E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    simp [convexMeasureDef_696, ZMod.card]
  set d := Fintype.card E.w.D
  set N := ⌈E.Z ^ 5⌉₊
  have hqt : (q : ℝ) ≤ (E.P : ℝ) ^ N := by
    have : q ≤ E.P ^ N := hq
    exact_mod_cast this
  have hlq : Real.log q ≤ N * Real.log E.P := by
    rw [← Real.log_pow]; exact Real.log_le_log polynomial_rings_eq_lem_1442 hqt
  have hdP : (d : ℝ) * Real.log E.P ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_log_le_hyp_12 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1.le
  have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hN : (N : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  rw [hcard, Real.log_pow]
  have h_log_le_hyp_682 : 0 ≤ Real.log E.Z := Real.log_nonneg (by linarith)
  calc (d : ℝ) * Real.log q ≤ d * (N * Real.log E.P) := mul_le_mul_of_nonneg_left hlq core_arithmetic_exists_lem_828
    _ = N * (d * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hN (hdP.trans h_log_card_le_hyp_24) (mul_nonneg core_arithmetic_exists_lem_828 h_log_le_hyp_12) (by positivity)
    _ ≤ E.Z ^ 8 := by
        have core_arithmetic_eq_lem_23628 : E.Z ^ 5 + 1 ≤ E.Z ^ 7 := by
          have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
          have h7 : E.Z ^ 7 = E.Z ^ 5 * E.Z ^ 2 := by ring
          have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ E.Z ^ 5 by positivity)]
        calc (E.Z ^ 5 + 1) * E.Z ≤ E.Z ^ 7 * E.Z := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (by linarith)
          _ = E.Z ^ 8 := by ring

theorem integral_le_lem_136 (g : CoreArithmeticNs2422) (a : ℝ → ℝ≥0) (h1 : ∀ μ, a μ ≤ 1)
    (h0 : ∀ μ, (∀ i < g.K, μ ∉ g.absDef_114 i) → a μ = 0) :
    ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) / μ ≤ g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with h_step_hyp_21066
  have hβ := g.val_fld_5168
  have hB : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.val_fld_6058; positivity))
  have hsupp : ∀ μ, μ ∉ Set.Ioc g.β B → a μ = 0 := by
    intro μ hμ
    apply h0
    intro i hi hmem
    apply hμ
    obtain ⟨hl, hr⟩ := hmem
    refine ⟨lt_of_le_of_lt ?_ hl, le_trans hr ?_⟩
    · exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.val_fld_6058; positivity))
    · apply mul_le_mul_of_nonneg_left _ hβ.le
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ g.val_fld_6058.le
      exact_mod_cast hi
  have hg : Integrable ((Set.Ioc g.β B).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc g.β B) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  calc ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) / μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β B).indicator (fun μ => μ⁻¹) μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => ?_) hg
          (Filter.Eventually.of_forall fun μ => ?_)
        · by_cases hμ : μ ∈ Set.Ioc g.β B
          · exact div_nonneg (by positivity) (by linarith [hμ.1])
          · simp [hsupp μ hμ]
        · by_cases hμ : μ ∈ Set.Ioc g.β B
          · rw [Set.indicator_of_mem hμ]
            show (a μ : ℝ) / μ ≤ μ⁻¹
            rw [div_eq_mul_inv]
            have : 0 < μ := by linarith [hμ.1]
            calc (a μ : ℝ) * μ⁻¹ ≤ 1 * μ⁻¹ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast h1 μ) (by positivity)
              _ = μ⁻¹ := one_mul _
          · simp [hsupp μ hμ, hμ]
    _ = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (show Set.Ioc g.β B ⊆ Set.Ioi (0 : ℝ) from fun μ hμ => lt_trans hβ hμ.1)]
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le hB, integral_inv_of_pos hβ (lt_of_lt_of_le hβ hB)]
    _ = g.K * g.η := by
        rw [show B / g.β = Real.exp (g.K * g.η) by rw [h_step_hyp_21066]; field_simp, Real.log_exp]

theorem card_le_lem_728 (E : SchemesCurvesNs564 L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis E.w.b]
  have h_step_hyp_29356 : 5 ≤ E.P := E.core_arithmetic_le_lem_6742
  have h2 : (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ E.P)) _
  exact h2.trans (h3.trans E.pow_le)

theorem convex_measure_le_lem_4138 (E : SchemesCurvesNs564 L) {m : ℕ} {f : ArtinGaloisNs950 L} (hf : ∀ τ j, f τ j ≤ m) (hm : (m : ℝ) ≤ E.Z) :
    sumDef_566 m (E.IsSubmoduleIffPred f) ≤ E.Z ^ 4 := by
  have hon := ArtinGaloisNs1624.convex_measure_le_lem_3034 E hf
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_le_hyp_7728 : (E.g.K : ℝ) * E.g.η ≤ E.Z := by
    have h1 := E.exp_le_of_log_lem_10
    have h2 := Real.add_one_le_exp ((E.g.K : ℝ) * E.g.η)
    linarith
  have h_sum_hyp_174 : ∀ τ, IsPrimeSumIntegralNeZeroPred m (E.IsSubmoduleIffPred f τ) ≤ m * E.Z := by
    intro τ
    obtain ⟨-, hT, h1⟩ := hon τ
    unfold IsPrimeSumIntegralNeZeroPred
    calc ∑ k ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (E.IsSubmoduleIffPred f τ k μ : ℝ) / μ
        ≤ ∑ _k ∈ Finset.range m, E.Z :=
          Finset.sum_le_sum fun k _ => (integral_le_lem_136 E.g (E.IsSubmoduleIffPred f τ k) (h1 k) (hT.2 k)).trans h_le_hyp_7728
      _ = m * E.Z := by simp
  have hd := card_le_lem_728 E
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  unfold sumDef_566
  calc ∑ τ, IsPrimeSumIntegralNeZeroPred m (E.IsSubmoduleIffPred f τ) ≤ ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, (m : ℝ) * E.Z :=
        Finset.sum_le_sum fun τ _ => h_sum_hyp_174 τ
    _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (m * E.Z) := by simp
    _ ≤ E.Z * (E.Z * E.Z) :=
        mul_le_mul hd (mul_le_mul_of_nonneg_right hm (by linarith)) (by positivity) (by linarith)
    _ = E.Z ^ 3 := by ring
    _ ≤ E.Z ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)

end ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs772

end
