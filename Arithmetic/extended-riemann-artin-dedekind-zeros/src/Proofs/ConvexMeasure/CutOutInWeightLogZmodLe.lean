module

public import Proofs.ConvexMeasure.CutOutInWeightSqrtExistsPred2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482LogCardZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem log_zmod_le_lem_4 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {K P' P : σ → AbelianHeightsNs136} {q q₂ q₃ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ MatrixLinearNs1250 S₁ h_step_hyp_30626 CoreArithmeticNs1070 s : ℝ} (θ : ℝ≥0) (u : ConvexMeasureNs1988 w (∀ α, ZMod (q α))),
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, (P' α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ CoreArithmeticNs1070 → CoreArithmeticNs1070 ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, sumIntegralDef sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P α) ≤ CoreArithmeticNs1070 ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 40 * Real.log sc.T ≤ U) →
    zc ≤ lo → lo + ((c : ℝ) + 60) * Real.log sc.T ≤ U →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, q₃ α ∣ q₂ α) → (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₂ α) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 20 * Real.log sc.T) →
    WittSubspaceNs42 u R D o → ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η K) u lo U δ →
    (∀ X : towerBound → ∀ α, ZMod (q α), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem ((card_prop_lem_8 θ u).Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, ZmodLogZmodStruct w sc (q₂ α) (convexMeasureDef_770 h η P' α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le IsZmodZmodEqPred20 u (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (δ' * Real.sqrt (Fintype.card σ))) →
    TensorLiouvilleNs16 u S Λ e₀ →
    ConvexMeasureStruct30 MatrixLinearNs1250 S₁ h_step_hyp_30626 → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * (θ + 1) * s * (1 + Real.log (s / h_step_hyp_30626)) + 3 ≤ S₁ → D + S₁ ^ 6 * Real.log MatrixLinearNs1250 ≤ MatrixLinearNs1250 / 10 ^ 9 →
    ∃ st : AbelianHeightsNs16 w sc h η P q'' (D + 3 * S₁ ^ 6 * Real.log MatrixLinearNs1250) (R + 20 * (θ + 1) * s * (1 + Real.log (s / h_step_hyp_30626)) + 3)
        (o + (2 * θ + 8) * h_step_hyp_30626)
        (Real.sqrt (IsSqrtExistsPred2 sc (∑ α, sumIntegralDef sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P α)) (Fintype.card σ) CoreArithmeticNs1070
          (δ + 3 * ConvexMeasureNs1482.tendstoDef sc 4) (δ' + 4 * ConvexMeasureNs1482.tendstoDef sc 4) e₀ Λ S / Fintype.card σ)),
      st.y = core_arithmetic_prop_of_inj_lem 1 q'' (card_prop_lem_8 θ u) ∧
        ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * ConvexMeasureNs1482.tendstoDef sc 4) := by
  obtain ⟨IsCoreArithmeticLtPred24, hcb⟩ := log_zmod_le_lem_12
  obtain ⟨cc, hcc⟩ := ConvexMeasureNs1482.log_exists_lem_70
  obtain ⟨matrix_deriv_coeff_eq_lem, hca⟩ := ConvexMeasureNs1482.log_card_zmod_le_lem_12
  refine ⟨max (max IsCoreArithmeticLtPred24 cc) matrix_deriv_coeff_eq_lem, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ K P' P q q₂ q₃ q'' Q _ _ _ _ _ R D o δ δ' S Λ e₀ MatrixLinearNs1250 S₁ h_step_hyp_30626 CoreArithmeticNs1070 s θ u
    hT he hsup h_eq_hyp_7420 h_step_hyp_17628 h_step_hyp_22166 hθ hKP h_step_hyp_32178 hσ h_le_hyp_12162 h_le_hyp_4398 h_step_hyp_9926 hU hq h_log_le_hyp_308 h_log_le_hyp_304 h_step_hyp_36952 h_step_hyp_51850 h_step_hyp_15588 h_step_hyp_14242 h_step_hyp_39732 h_step_hyp_43290
    h_step_hyp_4534 hQ log_height_finrank_le_lem_62 h_step_hyp_46372 h_step_hyp_16176 hle absDef_164 h_card_lt_hyp hs1 hsS h_log_hyp_70 hRS h_mem_hyp_3828
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_step_hyp_19836 : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ val_fld_5822
  have h_step_hyp_23620 : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun hab => pow_le_pow_right₀ val_fld_5822 hab
  have hcast : ∀ {x y : ℝ} (n : ℕ), 0 ≤ x → x * sc.T ^ n ≤ y → x ≤ y :=
    fun n hx hxy => le_trans (le_mul_of_one_le_right hx (h_step_hyp_19836 n)) hxy
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h_step_hyp_25708 : ∀ α, (q₃ α : ℝ) ≤ q₂ α := fun α => hcast _ (Nat.cast_nonneg _) (h_step_hyp_14242 α)
  have h_log_le_hyp_652 : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have h1 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (h_step_hyp_51850 α)
    have h2 := Real.log_le_log (hpos (q₂ α)) h1
    linarith [hq α]
  have h_log_hyp_374 : ∀ α, Real.log (q₃ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q₃ α)) (h_step_hyp_25708 α)).trans (h_log_le_hyp_652 α)
  have h_log_le_hyp_1066 : ∀ α, zc ≤ Real.log (q₂ α) := fun α =>
    (h_step_hyp_39732 α).trans (Real.log_le_log (hpos (q₃ α)) (h_step_hyp_25708 α))
  have h_log_hyp_440 : ∀ α, Real.log (Q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [(hQ α).2]
  have h_log_hyp_64 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_log_hyp_440 α).trans hU
  have h_step_hyp_30116 : ∀ α, (q₂ α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (hcast 4 (Nat.cast_nonneg _) (h_step_hyp_51850 α)) (pow_nonneg val_fld_2864.le _)) (h_step_hyp_4534 α)
  have h_step_hyp_42348 : ∀ α, (q₃ α : ℝ) * sc.T ^ cc ≤ q₂ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (h_step_hyp_23620 ((le_max_right IsCoreArithmeticLtPred24 cc).trans (le_max_left _ _))) (Nat.cast_nonneg _)) (h_step_hyp_14242 α)
  have h_step_hyp_62576 : ∀ X : σ → AbelianHeightsNs136, (∀ α, (X α).ConvexMeasureSitesNs2 m k₀ k₁) → ∀ α, (convexMeasureDef_368 θ X α).ConvexMeasureSitesNs2 m k₀ k₁ := by
    intro X hX α
    have h_step_hyp_7150 := hX α
    simp only [AbelianHeightsNs136.ConvexMeasureSitesNs2] at h_step_hyp_7150 ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h_step_hyp_7150
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      simp only [convexMeasureDef_368]
      exact min_le_min_right _ (h1 k hij)
    · intro j k
      simp only [convexMeasureDef_368]
      exact (min_le_left _ _).trans (h2 j k)
    · intro j k hj
      simp only [convexMeasureDef_368, h3 j k hj]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
    · intro j k coeff_ne_zero_of_val_lem
      apply h4 j k
      intro h0
      apply coeff_ne_zero_of_val_lem
      simp only [convexMeasureDef_368, h0]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  have h_step_hyp_19404 := h_step_hyp_62576 P' h_step_hyp_17628
  have h_step_hyp_29604 : ∀ α, (fun j μ => convexMeasureDef_770 h η K α j μ - θ) = convexMeasureDef_770 h η P α := by
    intro α; funext j μ
    simp only [convexMeasureDef_770, AbelianHeightsNs136.convex_measure_eq_lem_2594]
    split_ifs
    · exact hKP α j _
    · exact zero_tsub θ
  have h_step_hyp_16234 : ∀ α, (fun j μ => convexMeasureDef_770 h η P' α j μ - θ) = convexMeasureDef_770 h η P α := by
    intro α; funext j μ
    simp only [convexMeasureDef_770, AbelianHeightsNs136.convex_measure_eq_lem_2594]
    split_ifs
    · exact h_step_hyp_32178 α j _
    · exact zero_tsub θ
  have h_step_hyp_30848 : ∀ (X : σ → AbelianHeightsNs136) α, convexMeasureDef_770 h η (convexMeasureDef_368 θ X) α = fun j μ => min (convexMeasureDef_770 h η X α j μ) θ := by
    intro X α; funext j μ
    simp only [convexMeasureDef_770, AbelianHeightsNs136.convex_measure_eq_lem_2594, convexMeasureDef_368]
    split_ifs
    · rfl
    · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm
  have h_step_hyp_21566 := h_step_hyp_30848 P'
  have h_nonempty_hyp_36 : ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (convexMeasureDef_770 h η P' α)) := fun α =>
    (hsup _ (h_step_hyp_17628 α)).1 (Q α) (hQ α).1 (h_log_hyp_440 α)
  have h_nonempty_hyp_24 : ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun j μ => min (convexMeasureDef_770 h η P' α j μ) θ)) := fun α => by
    rw [← h_step_hyp_21566 α]; exact (hsup _ (h_step_hyp_19404 α)).1 (Q α) (hQ α).1 (h_log_hyp_440 α)
  have h_nonempty_hyp_22 : ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun j μ => convexMeasureDef_770 h η P' α j μ - θ)) := fun α => by
    rw [h_step_hyp_16234 α]; exact (hsup _ (h_step_hyp_22166 α)).1 (Q α) (hQ α).1 (h_log_hyp_440 α)
  have h_step_hyp_56148 : ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : ZmodLogZmodStruct w sc n (fun j μ => min (convexMeasureDef_770 h η P' α j μ) θ), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro α n _ h1 h2
    rw [← h_step_hyp_21566 α]
    exact (hsup _ (h_step_hyp_19404 α)).2 n h1 h2
  have hex' : ∀ α, ∃ ζ : ZmodLogZmodStruct w sc (q₂ α) (convexMeasureDef_770 h η P' α), ConvexMeasureNs1482.AbsZmodStruct2 ζ := fun α =>
    (hsup _ (h_step_hyp_17628 α)).2 (q₂ α) (h_log_le_hyp_1066 α) (h_log_le_hyp_652 α)
  choose ζ' hζ' using hex'
  have h_ne_zero_hyp_552 : 0 < ConvexMeasureNs1482.tendstoDef sc 4 := by
    unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_pos_of_pos val_fld_2864 _
  have h_le_hyp_15132 : Real.sqrt (∑ _α : σ, ConvexMeasureNs1482.tendstoDef sc 4 ^ 2) = ConvexMeasureNs1482.tendstoDef sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h_ne_zero_hyp_552.le, mul_comm]
  have val_fld_6406 : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have h_step_hyp_62554 : ∀ X : σ → AbelianHeightsNs136, (∀ α, (X α).ConvexMeasureSitesNs2 m k₀ k₁) →
      ∀ α, AbelianHeightsNs136.ConvexMeasureSitesNs2 (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) m k₀ k₁ := by
    intro X hX α
    have h_step_hyp_7150 := hX α
    simp only [AbelianHeightsNs136.ConvexMeasureSitesNs2] at h_step_hyp_7150 ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h_step_hyp_7150
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
    · intro j k
      have hp := h2 j k
      have hm : min (X α j k) θ ≤ 1 := (min_le_left _ _).trans hp
      calc (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
        _ = 1 := by norm_num
    · intro j k hj
      simp [h3 j k hj, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
    · intro j k coeff_ne_zero_of_val_lem
      apply h4 j k
      intro h0
      apply coeff_ne_zero_of_val_lem
      simp [h0, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have h_step_hyp_49816 : ∀ (X : σ → AbelianHeightsNs136) α, AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (convexMeasureDef_770 h η X α + fun j μ => min (convexMeasureDef_770 h η X α j μ) θ) := by
    intro X α; funext j μ
    simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, convexMeasureDef_770, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    split_ifs
    · rfl
    · simp [min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have h_step_hyp_26442 := h_step_hyp_62554 P' h_step_hyp_17628
  have h_step_hyp_4584 := h_step_hyp_49816 P'
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q' α) (convexMeasureDef_770 h η K α)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q' α) (fun m μ => min (convexMeasureDef_770 h η K α m μ) θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q' α) (fun m μ => convexMeasureDef_770 h η K α m μ - θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q' α)
          ((1 / 2 : ℝ≥0) • (convexMeasureDef_770 h η K α + fun m μ => min (convexMeasureDef_770 h η K α m μ) θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hsup _ (h_eq_hyp_7420 α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_⟩
    · rw [← h_step_hyp_30848 K α]; exact (hsup _ (h_step_hyp_62576 K h_eq_hyp_7420 α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [h_step_hyp_29604 α]; exact (hsup _ (h_step_hyp_22166 α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← h_step_hyp_49816 K α]; exact (hsup _ (h_step_hyp_62554 K h_eq_hyp_7420 α)).1 (Q' α) (hQ' α).1 (hQ' α).2
  have h_step_hyp_34292 : ∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ZmodLogZmodStruct w sc q' (fun m μ => min (convexMeasureDef_770 h η K α m μ) θ), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro q' _ h1 h2 α
    rw [← h_step_hyp_30848 K α]
    exact (hsup _ (h_step_hyp_62576 K h_eq_hyp_7420 α)).2 q' (h_log_le_hyp_308.trans h1) h2
  have h_step_hyp_24414 : lo + ((matrix_deriv_coeff_eq_lem : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc : (matrix_deriv_coeff_eq_lem : ℝ) ≤ ((max (max IsCoreArithmeticLtPred24 cc) matrix_deriv_coeff_eq_lem : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have := mul_le_mul_of_nonneg_right hc h_log_height_hyp_12
    linarith
  have h_log_le_hyp_142 : ((matrix_deriv_coeff_eq_lem : ℝ) + 30) * Real.log sc.T ≤ U := by
    obtain ⟨α⟩ := (inferInstance : Nonempty σ)
    have hc : (matrix_deriv_coeff_eq_lem : ℝ) ≤ ((max (max IsCoreArithmeticLtPred24 cc) matrix_deriv_coeff_eq_lem : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have h1 : sc.T ^ (max (max IsCoreArithmeticLtPred24 cc) matrix_deriv_coeff_eq_lem) ≤ (q₂ α : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg val_fld_2864.le _)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q₃ α)))) (h_step_hyp_14242 α)
    have h2 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (h_step_hyp_51850 α)
    have h3 : Real.log (sc.T ^ (max (max IsCoreArithmeticLtPred24 cc) matrix_deriv_coeff_eq_lem)) ≤ Real.log (q α) :=
      Real.log_le_log (pow_pos val_fld_2864 _) (h1.trans h2)
    rw [Real.log_pow] at h3
    have := mul_le_mul_of_nonneg_right hc h_log_height_hyp_12
    linarith [hq α]
  have h_eq_hyp_9098 := hca (p := convexMeasureDef_770 h η K) hT hσ hU hθ h_step_hyp_24414 h_log_le_hyp_142 u hex h_step_hyp_34292 h_step_hyp_46372
  have h_eq_hyp_4304 : (fun α j μ => convexMeasureDef_770 h η K α j μ - θ) = convexMeasureDef_770 h η P := by
    funext α; exact h_step_hyp_29604 α
  have h_step_hyp_28824 : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) (card_prop_lem_8 θ u) lo (U - 10 * Real.log sc.T) (δ + 3 * ConvexMeasureNs1482.tendstoDef sc 4) :=
    h_eq_hyp_4304 ▸ h_eq_hyp_9098
  have h_step_hyp_39380 : ∀ α (h_step_hyp_50368 : ZmodLogZmodStruct w sc (q₂ α) (convexMeasureDef_770 h η P α)), ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_50368 →
      MatrixLinearExpansionNs (card_prop_lem_8 θ (ζ' α).toConvexMeasureNs1988) h_step_hyp_50368.toConvexMeasureNs1988 (ConvexMeasureNs1482.tendstoDef sc 4) := by
    intro α
    set N : ℕ := ⌈sc.T ^ 10⌉₊ with hN
    have hN1 : sc.T ^ 10 ≤ (N : ℝ) := Nat.le_ceil _
    have hN2 : (N : ℝ) ≤ 2 * sc.T ^ 10 := by
      have := Nat.ceil_lt_add_one (pow_nonneg val_fld_2864.le 10 : (0 : ℝ) ≤ sc.T ^ 10)
      linarith [h_step_hyp_19836 10]
    have h_le_hyp_1950 : 0 < N := Nat.ceil_pos.mpr (pow_pos val_fld_2864 10)
    haveI : NeZero (Q α * N) := ⟨Nat.mul_ne_zero (NeZero.ne _) h_le_hyp_1950.ne'⟩
    have h_ne_zero_hyp_604 := hpos (Q α)
    have h_lt_hyp_628 : (0 : ℝ) < N := by exact_mod_cast h_le_hyp_1950
    have h_le_hyp_13386 : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * N : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_left hN1 h_ne_zero_hyp_604.le
    have h_log_le_hyp_632 : Real.log (N : ℝ) ≤ Real.log 2 + 10 * Real.log sc.T := by
      calc Real.log (N : ℝ) ≤ Real.log (2 * sc.T ^ 10) := Real.log_le_log h_lt_hyp_628 hN2
        _ = Real.log 2 + 10 * Real.log sc.T := by
          rw [Real.log_mul (by norm_num) (pow_pos val_fld_2864 10).ne', Real.log_pow]; push_cast; ring
    have h_log_le_hyp_690 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) val_fld_6406
    have h_log_hyp_502 : Real.log ((Q α * N : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
      rw [Nat.cast_mul, Real.log_mul h_ne_zero_hyp_604.ne' h_lt_hyp_628.ne']
      linarith [(hQ α).2]
    have h_log_le_hyp_916 : lo ≤ Real.log ((Q α * N : ℕ) : ℝ) := by
      have h_le_hyp_5634 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_hyp_1950
      rw [Nat.cast_mul, Real.log_mul h_ne_zero_hyp_604.ne' h_lt_hyp_628.ne']
      linarith [(hQ α).1, Real.log_nonneg h_le_hyp_5634]
    have h_nonempty_hyp_38 : Nonempty (w.ConvexMeasureNs1206 sc (Q α * N) (convexMeasureDef_770 h η P' α)) :=
      (hsup _ (h_step_hyp_17628 α)).1 (Q α * N) h_log_le_hyp_916 h_log_hyp_502
    have h_nonempty_hyp_32 : Nonempty (w.ConvexMeasureNs1206 sc (Q α * N) (fun j μ => min (convexMeasureDef_770 h η P' α j μ) θ)) := by
      rw [← h_step_hyp_21566 α]; exact (hsup _ (h_step_hyp_19404 α)).1 (Q α * N) h_log_le_hyp_916 h_log_hyp_502
    have hfH : Nonempty (w.ConvexMeasureNs1206 sc (Q α)
        ((1 / 2 : ℝ≥0) • (convexMeasureDef_770 h η P' α + fun j μ => min (convexMeasureDef_770 h η P' α j μ) θ))) := by
      rw [← h_step_hyp_4584 α]; exact (hsup _ (h_step_hyp_26442 α)).1 (Q α) (hQ α).1 (h_log_hyp_440 α)
    have h_le_hyp_11060 : ∃ h_step_hyp_2982 : ZmodLogZmodStruct w sc (q₂ α)
        ((1 / 2 : ℝ≥0) • (convexMeasureDef_770 h η P' α + fun j μ => min (convexMeasureDef_770 h η P' α j μ) θ)), ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_2982 := by
      rw [← h_step_hyp_4584 α]; exact (hsup _ (h_step_hyp_26442 α)).2 (q₂ α) (h_log_le_hyp_1066 α) (h_log_le_hyp_652 α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => convexMeasureDef_770 h η P' α j μ - θ) = b →
        ∀ h_step_hyp_50368 : ZmodLogZmodStruct w sc (q₂ α) b, ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_50368 → MatrixLinearExpansionNs (card_prop_lem_8 θ (ζ' α).toConvexMeasureNs1988) h_step_hyp_50368.toConvexMeasureNs1988 (ConvexMeasureNs1482.tendstoDef sc 4) := by
      intro b hb h_step_hyp_50368 h_step_hyp_28466
      subst hb
      obtain ⟨h_step_hyp_9794, h_mem_hyp_2364⟩ := h_step_hyp_56148 α (q₂ α) (h_log_le_hyp_1066 α) (h_log_le_hyp_652 α)
      exact hcc (w := w) (sc := sc) (q := q₂ α) (q' := q₃ α) (Q := Q α) (a := convexMeasureDef_770 h η P' α) (θ := θ)
        hT hθ (h_step_hyp_15588 α) (h_step_hyp_42348 α) (h_step_hyp_30116 α) (h_log_hyp_64 α) (h_nonempty_hyp_36 α) (h_nonempty_hyp_24 α) (h_nonempty_hyp_22 α)
        (h_step_hyp_56148 α (q₃ α) (h_step_hyp_39732 α) (h_log_hyp_374 α)) (Q₂ := Q α * N) h_le_hyp_13386 (h_log_hyp_502.trans hU) h_nonempty_hyp_38 h_nonempty_hyp_32 hfH h_le_hyp_11060
        (hζ' α) h_mem_hyp_2364 h_step_hyp_28466
    exact key _ (h_step_hyp_16234 α)
  have h_step_hyp_15400 : ∀ ζ : ∀ α, ZmodLogZmodStruct w sc (q₂ α) (convexMeasureDef_770 h η P α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le IsZmodZmodEqPred20 (card_prop_lem_8 θ u) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
        ((δ' + 4 * ConvexMeasureNs1482.tendstoDef sc 4) * Real.sqrt (Fintype.card σ)) := by
    intro ζ hζ
    have h1 := convex_measure_prop_lem_1688 (hle ζ' hζ') θ
    have h_step_hyp_47996 : MatrixLinearExpansionNs (card_prop_lem_8 θ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
        (ConvexMeasureNs1482.tendstoDef sc 4 * Real.sqrt (Fintype.card σ)) := by
      intro X hX
      rw [convex_measure_eq_lem_3404 θ (fun α => (ζ' α).toConvexMeasureNs1988) X hX, ← h_le_hyp_15132]
      exact (MatrixLinearExpansionNs.coreArithmeticDef_34 (e := fun _ => ConvexMeasureNs1482.tendstoDef sc 4) fun α => h_step_hyp_39380 α (ζ α) (hζ α)) X hX
    refine polynomial_rings_prop_lem_1776 (convex_measure_prop_lem_1752 h1 h_step_hyp_47996) ?_
    have h0 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 4 * Real.sqrt (Fintype.card σ) := mul_nonneg h_ne_zero_hyp_552.le (Real.sqrt_nonneg _)
    have e : (δ' + 4 * ConvexMeasureNs1482.tendstoDef sc 4) * Real.sqrt (Fintype.card σ) =
        δ' * Real.sqrt (Fintype.card σ) + 4 * (ConvexMeasureNs1482.tendstoDef sc 4 * Real.sqrt (Fintype.card σ)) := by ring
    rw [e]
    linarith
  have h_le_hyp_14406 : 0 < h_step_hyp_30626 := lt_of_lt_of_le (one_div_pos.mpr (by linarith [h_card_lt_hyp.prop_fld_2148])) h_card_lt_hyp.prop_fld_1112
  have h_le_hyp_4022 : 0 ≤ 1 + Real.log (s / h_step_hyp_30626) := by
    have h1 : 1 ≤ s / h_step_hyp_30626 := (one_le_div h_le_hyp_14406).mpr (le_trans h_card_lt_hyp.prop_fld_2226 hs1)
    have := Real.log_nonneg h1
    linarith
  have h_le_hyp_10488 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := θ.2
  have hp1 : 0 ≤ (θ : ℝ) * s * (1 + Real.log (s / h_step_hyp_30626)) := mul_nonneg (mul_nonneg h_ne_zero_hyp_2022 (by linarith)) h_le_hyp_4022
  have hp2 : 0 ≤ s * (1 + Real.log (s / h_step_hyp_30626)) := mul_nonneg (by linarith) h_le_hyp_4022
  have coreArithmeticDef_1016 : 20 * ((θ : ℝ) + 1) * s * (1 + Real.log (s / h_step_hyp_30626)) =
      20 * ((θ : ℝ) * s * (1 + Real.log (s / h_step_hyp_30626))) + 20 * (s * (1 + Real.log (s / h_step_hyp_30626))) := by ring
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * s * (1 + Real.log (s / h_step_hyp_30626)) + 1 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / h_step_hyp_30626)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / h_step_hyp_30626))) := by ring
    linarith
  have h_step_hyp_39036 : 0 ≤ S₁ ^ 6 * Real.log MatrixLinearNs1250 :=
    mul_nonneg (pow_nonneg (by linarith [h_card_lt_hyp.prop_fld_2148]) _) (Real.log_nonneg (by linarith [h_card_lt_hyp.prop_fld_1016]))
  have hD : D ≤ MatrixLinearNs1250 / 10 ^ 9 := by linarith
  have hH : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ s ^ 2 := by
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    exact h_log_hyp_70
  have h_eq_hyp_670 := log_prop_of_card_lem_4 h_card_lt_hyp θ (h_le_hyp_10488.trans (by linarith)) hs1 hsS hH hR hR' hD log_height_finrank_le_lem_62
  have h_step_hyp_48370 : sc.e ≤ (sc.T ^ IsCoreArithmeticLtPred24)⁻¹ := le_trans he (inv_anti₀ (pow_pos val_fld_2864 _) (h_step_hyp_23620 ((le_max_left IsCoreArithmeticLtPred24 cc).trans (le_max_left _ _))))
  have hRb : R + 20 * θ * s * (1 + Real.log (s / h_step_hyp_30626)) + 1 + 20 * s * (1 + Real.log (s / h_step_hyp_30626)) + 2 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / h_step_hyp_30626)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / h_step_hyp_30626))) := by ring
    have matrix_linear_eq_lem_9940 : 20 * s * (1 + Real.log (s / h_step_hyp_30626)) = 20 * (s * (1 + Real.log (s / h_step_hyp_30626))) := by ring
    linarith
  have h_step_hyp_6132 : ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U - 10 * Real.log sc.T + 30 * Real.log sc.T) zc := by
    intro X hX
    exact ⟨fun Q' _ h1 h2 => (hsup X hX).1 Q' h1 (by linarith), fun q' _ h1 h2 => (hsup X hX).2 q' h1 (by linarith)⟩
  have h_step_hyp_39754 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hqb : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U - 10 * Real.log sc.T := fun α => by
    linarith [hq α]
  have hQb : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
    fun α => ⟨(hQ α).1, by linarith [(hQ α).2]⟩
  obtain ⟨st, h_step_hyp_54770, h_step_hyp_36038⟩ := hcb (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (P := P) (q := q) (q₂ := q₂) (q'' := q'') (Q := Q)
    (R := R + 20 * θ * s * (1 + Real.log (s / h_step_hyp_30626)) + 1) (D := D + S₁ ^ 6 * Real.log MatrixLinearNs1250)
    (o := o + (2 * θ + 3) * h_step_hyp_30626) (δ := δ + 3 * ConvexMeasureNs1482.tendstoDef sc 4) (δ' := δ' + 4 * ConvexMeasureNs1482.tendstoDef sc 4) (S := S) (Λ := Λ)
    (e₀ := e₀) (MatrixLinearNs1250 := MatrixLinearNs1250) (S₁ := S₁) (h_step_hyp_30626 := h_step_hyp_30626) (CoreArithmeticNs1070 := CoreArithmeticNs1070) (s := s)
    (card_prop_lem_8 θ u) hT h_step_hyp_48370 h_step_hyp_6132 h_step_hyp_22166 hσ h_le_hyp_12162 h_le_hyp_4398 h_step_hyp_9926 h_step_hyp_39754 hqb h_step_hyp_36952 h_step_hyp_51850 h_step_hyp_43290 h_step_hyp_4534 hQb h_eq_hyp_670 h_step_hyp_28824 h_step_hyp_16176 h_step_hyp_15400
    (convex_measure_eq_lem_5460 θ absDef_164) h_card_lt_hyp hs1 hsS h_log_hyp_70 hRb h_mem_hyp_3828
  have h_le_hyp_8732 : ConvexMeasureNs1482.convexMeasureDef_656 sc ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
    unfold ConvexMeasureNs1482.convexMeasureDef_656 ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_13930 : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * ConvexMeasureNs1482.tendstoDef sc 4) := by
    intro Q' _ h1 h2 J
    have h2' : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
      fun α => ⟨(h2 α).1, by linarith [(h2 α).2]⟩
    exact polynomial_rings_prop_lem_1776 (h_step_hyp_36038 Q' h1 h2' J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨{ ζ := st.ζ, good := st.good, y := st.y, rat := ?_, sum_ne_zero_of_abs_lem := st.sum_ne_zero_of_abs_lem }, h_step_hyp_54770, h_step_hyp_13930⟩
  have hr := st.rat
  convert hr using 1 <;> ring

end ArtinDedekindLSeries.CutOutInWeight
