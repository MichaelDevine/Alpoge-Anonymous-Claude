module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs682
open AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone.ConvexMeasureNs2132

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}


theorem card_le_of_measurable_lem_8 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lo hi : ℝ}
    (hlo : 0 < lo) (h_subset_hyp_240 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {v : OnePoint (ZMod p)} (core_arithmetic_eq_lem_15176 : v ∉ N) {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L') {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) :
    t * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * (m + 1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (t • primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (U.indicator 1)) L) (zmodDef_20 S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne t 0 with rfl | matrix_linear_exists_lem_1318
  · simp [ConvexMeasureNs1422.convex_measure_eq_zero_lem_968]
  have h_lt_hyp_462 : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.mpr matrix_linear_exists_lem_1318
  have hhi : 0 < hi := h_lt_hyp_462.trans_le ht
  set ξ := zmodDef_20 S n N U m E₁ E₂ with h_step_hyp_45016
  set ε : ℝ := (N.card : ℝ)⁻¹ with h_step_hyp_16728
  set ℓ := primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) with h_step_hyp_52982
  set κ := primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) with h_step_hyp_31482
  have val_fld_4070 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hε0 : 0 < ε := inv_pos.mpr val_fld_4070
  have prop_fld_734 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hgm : Measurable (artinGaloisDef_1432 U) := (measurable_real_toNNReal).indicator hU
  have h_step_hyp_3412 : ∀ μ, (artinGaloisDef_1432 U μ : ℝ) ≤ hi := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ, Real.coe_toNNReal']
      exact max_le (h_subset_hyp_240 hμ).2 hhi.le
    · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ, hhi.le]
  have hgb : ∃ B : ℝ≥0, ∀ μ, artinGaloisDef_1432 U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hhi.le]; exact h_step_hyp_3412 μ⟩
  have h_step_hyp_13988 : ConvexMeasureNs1140 p (artinGaloisDef_1432 U) := by
    have h := (measurable_sum_mem_lem (p := p) hgm hgb).1
    rwa [measurable_exists_lem_6 hUI] at h
  have h_step_hyp_13594 : ∀ μ, lo * (artinGaloisDef_1432 U μ : ℝ) ≤ (artinGaloisDef_1432 U μ : ℝ) * artinGaloisDef_1432 U μ := fun μ => by
    by_cases hμ : μ ∈ U
    · have h1 : (artinGaloisDef_1432 U μ : ℝ) = μ := by
        simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ, Real.coe_toNNReal']
        exact max_eq_left (hlo.le.trans (h_subset_hyp_240 hμ).1)
      rw [h1]
      exact mul_le_mul_of_nonneg_right (h_subset_hyp_240 hμ).1 (hlo.le.trans (h_subset_hyp_240 hμ).1)
    · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]
  have h_le_hyp_14792 : κ ≤ hi * ℓ := by
    rw [h_step_hyp_31482, h_step_hyp_52982]
    unfold primeIntegralPrimeDef primeIntegralPrimeDef_2
    rw [← integral_const_mul]
    exact integral_mono (core_arithmetic_le_lem_102 h_step_hyp_13988 h_step_hyp_13988) ((matrix_linear_exists_lem_1090 h_step_hyp_13988).const_mul hi) fun μ =>
      mul_le_mul_of_nonneg_right (h_step_hyp_3412 μ) (NNReal.coe_nonneg _)
  have h_step_hyp_12678 : lo * ℓ ≤ κ := by
    rw [h_step_hyp_31482, h_step_hyp_52982]
    unfold primeIntegralPrimeDef primeIntegralPrimeDef_2
    rw [← integral_const_mul]
    exact integral_mono ((matrix_linear_exists_lem_1090 h_step_hyp_13988).const_mul lo) (core_arithmetic_le_lem_102 h_step_hyp_13988 h_step_hyp_13988) h_step_hyp_13594
  have h_step_hyp_7750 : 0 ≤ ℓ := by
    rw [h_step_hyp_52982]
    unfold primeIntegralPrimeDef_2
    exact integral_nonneg fun μ => NNReal.coe_nonneg _
  set θ : ℝ≥0 := t / hi.toNNReal with h_step_hyp_38700
  have h_eq_hyp_7754 : (hi.toNNReal : ℝ) = hi := Real.coe_toNNReal _ hhi.le
  have h_norm_le_hyp_48 : (θ : ℝ) = t / hi := by rw [h_step_hyp_38700, NNReal.coe_div, h_eq_hyp_7754]
  have h_ne_zero_hyp_728 : (θ : ℝ) * hi = t := by rw [h_norm_le_hyp_48]; field_simp
  have h_le_hyp_10488 : θ ≤ 1 := by
    have h : (θ : ℝ) ≤ 1 := by rw [h_norm_le_hyp_48, div_le_one hhi]; exact ht
    exact_mod_cast h
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := θ.2
  have h_step_hyp_49208 := convex_measure_prop_of_measurable_lem_40 hW hU hUI hm prop_fld_734 (n := n)
  obtain ⟨I, hI⟩ := hE.1
  have h_finrank_le_hyp_46 := ConvexMeasureNs2250.matrix_linear_prop_of_lin_indep_zmod_lem_2 hE hF
  have hL' : MatrixLinearNs1134 L' := MatrixLinearNs1134.snd h_finrank_le_hyp_46
  have h_eq_hyp_9734 := convex_measure_prop_of_zmod_lem_164 hF
  have h_sum_hyp_258 : AnalyticZeroFree.Cone.mass_2 p n (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) = (m + ε) * ℓ := by
    unfold AnalyticZeroFree.Cone.mass_2
    rw [AnalyticZeroFree.ConvexMeasureNs1286.sum_mem_lem_2202 hm _ ℓ (ε * ℓ)]
    · ring
    · intro i
      simp only [IsZmodLtPred2]
      split_ifs with h1 h2
      · rw [measurable_exists_lem_6 hUI]
      · rw [convex_measure_mem_lem_494 hUI, zmod_le_lem_108, h_step_hyp_16728, h_step_hyp_52982]
        push_cast
        ring
      · rw [convex_measure_eq_zero_lem_280]
        unfold primeIntegralPrimeDef_2
        simp
  set y' := θ • primeZmodDef_20 S n (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) L' with h_step_hyp_8376
  set z := t • primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (U.indicator 1)) L with h_step_hyp_5108
  have h_tendsto_hyp_12 : (hi.toNNReal : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W L') y' = t * ((m + ε) * ℓ) := by
    rw [h_step_hyp_8376, convex_measure_eq_lem_5064, convex_measure_eq_lem_4676 S h_step_hyp_49208 hL', h_sum_hyp_258, h_eq_hyp_7754, ← h_ne_zero_hyp_728]
    ring
  have h_step_hyp_16176 := card_eq_of_measurable_lem_10 S hW hU hUI hm hk hE
  have key : ∀ M : ℕ, 1 ≤ M → θ * norm_integral_eq_of_measurable_lem ξ ^ 2 - t * ((m + ε) * ℓ) - norm_integral_eq_of_measurable_lem y' * norm_integral_eq_of_measurable_lem ξ / √(M : ℝ) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) z ξ := by
    intro M hM
    obtain ⟨Z, J, hIJ, h_step_hyp_21332, h_step_hyp_49800⟩ := disjoint_exists_lem_62 (Fin M → ZMod (p ^ n)) I
    have h_step_hyp_51330 := CombinatoricsGraphNs104.card_eq_lem_652 h_step_hyp_49800
    have hind : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z := convex_measure_prop_of_disjoint_lem_2 hI h_step_hyp_51330 hIJ
    have hT : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) Z) := convex_measure_iff_lem_102.2 ⟨hE, h_step_hyp_21332, hind⟩
    set h_eq_hyp_5468 := zmodDef_338 S n N U m E₁ E₂ hi.toNNReal Z with h_step_hyp_5784
    have heq := convex_measure_eq_of_measurable_disjoint_lem_10 S hW hU hUI hm hk hE hi.toNNReal h_step_hyp_21332 h_step_hyp_49800 hI hIJ (N := N)
    have s0 : θ * norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v)
        (θ • zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) h_eq_hyp_5468 := by
      set u := zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with h_step_hyp_42056
      set Φ' : OnePoint (AlgClosureLoc6 p) → W.M.F := fun w => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂
        (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) w) with h_step_hyp_48670
      have h_step_hyp_30254 : ξ = (N.card : ℝ≥0)⁻¹ • submoduleDef p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) Φ' := rfl
      have core_arithmetic_exists_lem_758 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
      have h2 : 2 ≤ (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)).card := by rw [Finset.card_map]; omega
      have hs : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v ∉ N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) := by
        rw [Finset.mem_map' ]; exact core_arithmetic_eq_lem_15176
      have h_ne_zero_hyp_1202 : θ ≠ 0 := by
        intro h0
        have : (θ : ℝ) * hi = 0 := by rw [h0]; simp
        rw [h_ne_zero_hyp_728] at this
        exact matrix_linear_exists_lem_1318 (by exact_mod_cast this)
      have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_div]
        exact le_div_self (by positivity) (by positivity) (by exact_mod_cast h_le_hyp_10488)
      have h_card_le_hyp_236 : ((N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [Finset.card_map]; linarith
      have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero core_arithmetic_exists_lem_758 h_ne_zero_hyp_1202
      have hct := convex_measure_le_of_card_lem p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) h_card_le_hyp_236 h0 h_eq_hyp_5468
      have h_step_hyp_26934 : convexMeasureDef_844 p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) Φ' (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) =
          (N.card : ℝ≥0) • u := card_eq_of_measurable_lem_2 S hW hU hUI hm hk hE v
      have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
        rw [smul_smul, inv_div, div_mul_cancel₀ _ core_arithmetic_exists_lem_758]
      rw [h_step_hyp_26934, e1] at hct
      refine le_trans ?_ hct
      have hb' := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m + 1) (by omega)
      have matrix_linear_eq_zero_lem_1192 := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m) (by omega)
      have hpos : 0 ≤ tensorLiouvilleDef_126 (zmodDef_20 S n N U m E₁ E₂) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W Z)) := by
        rw [convex_measure_eq_lem_500]
        have hg := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W Z)
        refine le_trans ?_ hg
        exact mul_nonneg (inv_pos.mpr val_fld_4070).le
          (Finset.sum_nonneg fun w _ => convex_measure_le_of_zmod_lem_6 S h_step_hyp_21332.1 _ hb' matrix_linear_eq_zero_lem_1192 hE w)
      have prod_prop_lem := convex_measure_le_lem_3684 (zmodDef_20 S n N U m E₁ E₂) (zmodDef_20 S n N U m E₁ E₂)
        (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W Z))
      rw [convex_measure_eq_zero_lem_266, ← heq] at prod_prop_lem
      have polynomial_rings_le_of_mvpoly_poly_lem_152 : norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ tensorLiouvilleDef_126 ξ h_eq_hyp_5468 := by
        have h := prod_prop_lem
        linarith
      have hip : tensorLiouvilleDef_126 (submoduleDef p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) Φ') h_eq_hyp_5468 = N.card * tensorLiouvilleDef_126 ξ h_eq_hyp_5468 := by
        rw [h_step_hyp_30254, convex_measure_eq_lem_1146]
        push_cast
        field_simp
      rw [hip]
      have h_lt_hyp_2244 : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr h_ne_zero_hyp_1202
      have hd : (((N.card : ℝ≥0) / θ : ℝ≥0) : ℝ) = (N.card : ℝ) / (θ : ℝ) := by
        rw [NNReal.coe_div]
        norm_cast
      rw [hd, show (N.card : ℝ) * tensorLiouvilleDef_126 ξ h_eq_hyp_5468 / ((N.card : ℝ) / (θ : ℝ)) = θ * tensorLiouvilleDef_126 ξ h_eq_hyp_5468 by
        field_simp]
      exact mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 h_lt_hyp_2244.le
    have s1 := convex_measure_prop_of_measurable_card_lem_34 S hW hU hUI h_subset_hyp_240 hm hk hE hF h_ne_zero_hyp_728 hT.1
      (fun ω ω' h => h_eq_hyp_9734.1 ω ω' (congrArg Prod.fst h)) (fun ω ω' h => h_eq_hyp_9734.2 ω ω' (congrArg Prod.fst h)) h_eq_hyp_5468
      (convex_measure_prop_of_measurable_zmod_lem_2 S hW hU hUI hm hE hi.toNNReal hT)
    have s2 := convex_measure_prop_of_measurable_card_lem_44 S hW hU hUI hlo h_subset_hyp_240 hm hk hE hF t θ hM h_step_hyp_21332 h_step_hyp_49800 hI hIJ
    have witt_subspace_eq_lem_2272 := convex_measure_prop_of_measurable_disjoint_lem_10 S hW hU hUI hm hk hE core_arithmetic_eq_lem_15176 hF hi.toNNReal t h_step_hyp_21332 h_step_hyp_49800 hI hIJ
    have hdist : dist h_eq_hyp_5468 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W Z)) ≤ norm_integral_eq_of_measurable_lem ξ := by
      rw [h_step_hyp_5784, heq]
      have h := CoreArithmeticNs3666.convex_measure_eq_lem_7224 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W Z)) 0 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W Z))
      rw [convex_measure_eq_lem_2438, dist_self, add_zero] at h
      exact h.trans (le_of_eq rfl)
    have hsq : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
    have hd : norm_integral_eq_of_measurable_lem y' * dist h_eq_hyp_5468 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W Z)) / √(M : ℝ) ≤ norm_integral_eq_of_measurable_lem y' * norm_integral_eq_of_measurable_lem ξ / √(M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (convex_measure_eq_zero_lem_728 _)) hsq.le
    rw [← h_tendsto_hyp_12]
    linarith
  have hA : θ * norm_integral_eq_of_measurable_lem ξ ^ 2 - t * ((m + ε) * ℓ) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) z ξ := by
    have val_fld_5594 : 0 ≤ norm_integral_eq_of_measurable_lem y' * norm_integral_eq_of_measurable_lem ξ := mul_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((norm_integral_eq_of_measurable_lem y' * norm_integral_eq_of_measurable_lem ξ / δ) ^ 2)
    have h := key (M + 1) (by omega)
    have hsq : norm_integral_eq_of_measurable_lem y' * norm_integral_eq_of_measurable_lem ξ / δ < √(((M + 1 : ℕ)) : ℝ) := by
      rw [Real.lt_sqrt (div_nonneg val_fld_5594 hδ.le)]
      push_cast
      linarith
    have hs0 : 0 < √(((M + 1 : ℕ)) : ℝ) := lt_of_le_of_lt (div_nonneg val_fld_5594 hδ.le) hsq
    have h_step_hyp_47216 : norm_integral_eq_of_measurable_lem y' * norm_integral_eq_of_measurable_lem ξ / √(((M + 1 : ℕ)) : ℝ) ≤ δ := by
      rw [div_le_iff₀ hs0]
      rw [div_lt_iff₀ hδ] at hsq
      linarith
    linarith
  refine le_trans ?_ hA
  have hn2 : norm_integral_eq_of_measurable_lem ξ ^ 2 = (2 * m + 1 - 2 * ε + 2 * ε ^ 2) * κ := h_step_hyp_16176
  rw [hn2]
  have h_le_hyp_7182 : (t : ℝ) * (lo / hi) * ℓ ≤ θ * κ := by
    have h := mul_le_mul_of_nonneg_left h_step_hyp_12678 h_ne_zero_hyp_2022
    have e : (θ : ℝ) * (lo * ℓ) = t * (lo / hi) * ℓ := by
      rw [h_norm_le_hyp_48]; field_simp
    linarith
  have h_le_hyp_15000 : (θ : ℝ) * κ ≤ t * ℓ := by
    have h := mul_le_mul_of_nonneg_left h_le_hyp_14792 h_ne_zero_hyp_2022
    have e : (θ : ℝ) * (hi * ℓ) = t * ℓ := by
      rw [← h_ne_zero_hyp_728]; ring
    linarith
  have h_le_hyp_5262 : 0 ≤ κ := (mul_nonneg hlo.le h_step_hyp_7750).trans h_step_hyp_12678
  have f1 : 0 ≤ (2 * (m : ℝ) + 1) * (θ * κ - t * (lo / hi) * ℓ) :=
    mul_nonneg (by positivity) (by linarith)
  have f2 : 0 ≤ ε * (t * ℓ - θ * κ) := mul_nonneg hε0.le (by linarith)
  have linear_recurrence_eq_lem_228 : 0 ≤ ε ^ 2 * (θ * κ) := mul_nonneg (sq_nonneg _) (mul_nonneg h_ne_zero_hyp_2022 h_le_hyp_5262)
  nlinarith [f1, f2, linear_recurrence_eq_lem_228]

end AnalyticZeroFree.ConvexMeasureNs682
