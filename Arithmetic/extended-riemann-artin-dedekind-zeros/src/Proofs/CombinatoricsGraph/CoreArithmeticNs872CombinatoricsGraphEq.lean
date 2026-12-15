module

public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmetic1774
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.CutOutInWeightSqrtExistsPred2
public import Proofs.ConvexMeasure.ConvexMeasureNs642ConvexMeasureLe
public import Proofs.CoreArithmetic.ConvexMeasureNs2162LogLe228
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem combinatorics_graph_eq_of_log_card_lem (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → AbelianHeightsNs136} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ ζ ζ' : ∀ α, ZmodLogZmodStruct w sc (q α) (convexMeasureDef_770 h η P α),
      MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_step_hyp_17068, C₀, hS⟩ := log_le_lem_1588 hH
  refine ⟨h_step_hyp_17068, C₀, 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hS ce hce
  refine ⟨max c₁ 6000, ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq ζ ζ'
  have hΘ : 100 ≤ Θ := s.step.ge
  have prop_fld_1586 : Θ ^ 6000 ≤ sc.T :=
    (pow_le_pow_right₀ (by linarith) (le_max_right c₁ 6000)).trans s.step.pow_le
  have hsup := (hc₁ (w := w) (U := sc.T / 4) hx (MatrixLinearNs1402.mono hx (le_max_left _ _) le_rfl le_rfl s) hm le_rfl).1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hT : (0 : ℝ) < sc.T := by linarith
  have artin_galois_eq_lem_548 : ∀ α, MatrixLinearExpansionNs (ζ α).toConvexMeasureNs1988 (ζ' α).toConvexMeasureNs1988 (2 / sc.T) := by
    intro α
    have hb : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
      have := s.step.coreArithmeticDef_1150
      linarith
    obtain ⟨Q, h_ne_zero_hyp_604, hQq, h_step_hyp_20778, h_step_hyp_55370, h_le_hyp_1918⟩ :=
      ConvexMeasureNs2162.nat_deg_sum_iff_lem hΘ prop_fld_1586 hb (q α) (NeZero.pos (q α)) (hq α)
    haveI : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
    obtain ⟨J⟩ := (hsup (P α) (hP α)).1 Q h_step_hyp_20778 h_le_hyp_1918
    exact ConvexMeasureNs1482.convex_measure_prop_of_log_lem_74 hQq h_step_hyp_55370 J (ζ α) (ζ' α)
  have h2 : 2 / sc.T ≤ η := by
    have hη := s.step.coeff_eq_lem_930
    have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans prop_fld_1586
    have h1 : 1 ≤ η * Θ := by
      have h := mul_le_mul_of_nonneg_left s.step.eta hη.le
      rwa [mul_inv_cancel₀ hη.ne'] at h
    rw [div_le_iff₀ hT]
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_2356 hη.le, mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Θ)]
  intro X hX
  refine (MatrixLinearExpansionNs.coreArithmeticDef_34 artin_galois_eq_lem_548 X hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)

theorem log_card_le_lem_198 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → AbelianHeightsNs136} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (convexMeasureDef_770 h η P α)) (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (convexMeasureDef_770 h η P α)),
      MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_step_hyp_17068, C₀, C, hC, H⟩ := combinatorics_graph_eq_of_log_card_lem hH
  obtain ⟨h_step_hyp_53090, H₁⟩ := core_arithmetic_le_lem_4942 0
  refine ⟨max h_step_hyp_17068 h_step_hyp_53090, C₀, C, hC, fun ce hce => ?_⟩
  obtain ⟨c, hc⟩ := H ce (le_of_max_le_left hce)
  obtain ⟨c₂, hc₂⟩ := H₁ ce (le_of_max_le_right hce)
  refine ⟨max (max c c₂) 6000, ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq J ζ
  have hT := (hc₂ hx (MatrixLinearNs1402.mono hx (le_trans (le_max_right c c₂) (le_max_left _ _)) (Nat.zero_le _) le_rfl s)).1
  have hΘ : 100 ≤ Θ := s.step.ge
  have prop_fld_1586 : Θ ^ 6000 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (le_max_right _ _)).trans s.step.pow_le
  have h_card_lt_hyp := (ConvexMeasureNs2162.log_le_lem_228 hΘ prop_fld_1586).1
  have hcell : ∀ α, ∃ h_step_hyp_11688 : ZmodLogZmodStruct w sc (q α) (convexMeasureDef_770 h η P α), h_step_hyp_11688.toConvexMeasureNs1988 = (J α).toArtinGaloisNs814.toConvexMeasureNs1988 := by
    intro α
    obtain ⟨h_step_hyp_11688, h₀, _⟩ := ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 hT ((hq α).trans h_card_lt_hyp) (J α)
    exact ⟨h_step_hyp_11688, h₀⟩
  choose h_step_hyp_11688 h_norm_hyp_150 using hcell
  have key := hc hx (MatrixLinearNs1402.mono hx (le_trans (le_max_left c c₂) (le_max_left _ _)) le_rfl le_rfl s) hm hP hq h_step_hyp_11688 ζ
  simpa only [h_norm_hyp_150] using key

theorem sqrt_le_of_log_card_lem (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → AbelianHeightsNs136} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
    ∀ s : AbelianHeightsNs16 w sc h η P q D R o ε, coreArithmeticDef_414 s.y ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x h_step_hyp_47426 Θ w sc h η σ _ _ _ P m q _ D R o ε hx s hm hP hq ho h_le_hyp_14604 hε st
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.prime_val_lt_lem_2.prop_fld_1688)
  have hη := s.step.coeff_eq_lem_930
  have h_le_hyp_6070 : η ≤ 1 / 50 := s.step.convex_measure_le_lem_2342.trans (by norm_num)
  have hR : 0 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by positivity
  by_cases hU : ∃ X : towerBound → Box q, MatrixLinearNs1134 X
  · obtain ⟨X, hX⟩ := hU
    rw [matrix_linear_exists_lem_1344 _ X hX]
    have hBc := (convex_measure_iff_lem_316 (E := fun α ω => X ω α)).1 hX
    have h_step_hyp_22870 : ∀ α, (st.ζ α).Y (fun o => X o α) ∈ absDef_476 w.A (fun o => X o α) :=
      fun α => ⟨(st.ζ α).fix _ (hBc.1 α), (st.ζ α).mean _ (hBc.1 α)⟩
    have P' : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (st.ζ α).toConvexMeasureNs1988).Y X) ^ 2 = ∑ α, norm_integral_eq_of_measurable_lem ((st.ζ α).Y fun o => X o α) ^ 2 := by
      rw [← convex_measure_eq_zero_lem_266]
      simp only [← convex_measure_eq_zero_lem_266]
      exact ConvexMeasureNs1482.ConvexMeasureNs1524.sum_eq_lem_1202 hBc.2 h_step_hyp_22870 h_step_hyp_22870
    have val_fld_5822 : 1 / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hT
    have artin_galois_eq_lem_548 : ∀ α, norm_integral_eq_of_measurable_lem ((st.ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
      intro α
      have e1 := (abs_le.1 ((st.good α).finrank_abs_zmod_eq_lem _ (hBc.1 α))).2
      have e2 := CoreArithmeticNs130.ConvexMeasureNs642.convex_measure_le_lem_3722 (n := sc.n) hh hη h_le_hyp_6070 hm (hP α)
      linarith
    have hpi : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (st.ζ α).toConvexMeasureNs1988).Y X) ^ 2 ≤ ((m : ℝ) + 1) * Fintype.card σ := by
      rw [P']
      calc ∑ α, norm_integral_eq_of_measurable_lem ((st.ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
            Finset.sum_le_sum fun α _ => artin_galois_eq_lem_548 α
        _ = ((m : ℝ) + 1) * Fintype.card σ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hsq : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (st.ζ α).toConvexMeasureNs1988).Y X) ≤ Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card σ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hpi)
    have hm1 : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt sc.n + 1 := by
      have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) sc.n)
      have core_arithmetic_le_lem_1142 := Real.sqrt_nonneg (sc.n : ℝ)
      have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
      calc Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((Real.sqrt sc.n + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt sc.n + 1 := Real.sqrt_sq (by positivity)
    have hd := st.sum_ne_zero_of_abs_lem X hX
    have h_eq_hyp_6180 : norm_integral_eq_of_measurable_lem (st.y.Y X) ≤ dist (st.y.Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (st.ζ α).toConvexMeasureNs1988).Y X) +
        norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (st.ζ α).toConvexMeasureNs1988).Y X) := dist_triangle _ _ _
    have hs0 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
    nlinarith [mul_le_mul_of_nonneg_right hm1 hs0]
  · unfold coreArithmeticDef_414
    rw [dif_neg hU]
    exact hR

theorem card_le_lem_824 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → AbelianHeightsNs136} {m : ℕ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) →
    ∀ α, sumIntegralDef sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P α) ≤ m := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x h_step_hyp_47426 Θ w sc h η σ _ _ _ P m hx s hm hP α
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.prime_val_lt_lem_2.prop_fld_1688)
  exact CoreArithmeticNs130.ConvexMeasureNs642.convex_measure_le_lem_3722 hh s.step.coeff_eq_lem_930 (s.step.convex_measure_le_lem_2342.trans (by norm_num)) hm (hP α)

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
