module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinGaloisNs720ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

def IsSqrtExistsPred2 (sc : CoreArithmeticNs3364) (G M CoreArithmeticNs1070 δ δ' e₀ Λ S : ℝ) : ℝ :=
  (Real.sqrt G + ((δ' + ConvexMeasureNs1482.convexMeasureDef_656 sc) * Real.sqrt M + e₀ + Λ * artinGaloisDef_72 (M * (sc.T ^ 4)⁻¹) S)) ^ 2 - G +
    20 * (δ + ConvexMeasureNs1482.convexMeasureDef_656 sc) * M * CoreArithmeticNs1070

theorem log_zmod_le_lem_12 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → AbelianHeightsNs136} {q q₂ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ MatrixLinearNs1250 S₁ h_step_hyp_30626 CoreArithmeticNs1070 s : ℝ} (v : ConvexMeasureNs1988 w (∀ α, ZMod (q α))),
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ CoreArithmeticNs1070 → CoreArithmeticNs1070 ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, sumIntegralDef sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P α) ≤ CoreArithmeticNs1070 ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T) →
    WittSubspaceNs42 v R D o → ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) v lo U δ →
    (∀ X : towerBound → ∀ α, ZMod (q α), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, ZmodLogZmodStruct w sc (q₂ α) (convexMeasureDef_770 h η P α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le IsZmodZmodEqPred20 v (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (δ' * Real.sqrt (Fintype.card σ))) →
    TensorLiouvilleNs16 v S Λ e₀ →
    ConvexMeasureStruct30 MatrixLinearNs1250 S₁ h_step_hyp_30626 → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * s * (1 + Real.log (s / h_step_hyp_30626)) + 2 ≤ S₁ → D ≤ MatrixLinearNs1250 / 10 ^ 9 →
    ∃ st : AbelianHeightsNs16 w sc h η P q'' (D + 2 * S₁ ^ 6 * Real.log MatrixLinearNs1250) (R + 20 * s * (1 + Real.log (s / h_step_hyp_30626)) + 2)
        (o + 5 * h_step_hyp_30626)
        (Real.sqrt (IsSqrtExistsPred2 sc (∑ α, sumIntegralDef sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P α)) (Fintype.card σ) CoreArithmeticNs1070 δ δ'
          e₀ Λ S / Fintype.card σ)),
      st.y = core_arithmetic_prop_of_inj_lem 1 q'' v ∧
        ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) st.y lo (U - 10 * Real.log sc.T) (δ + ConvexMeasureNs1482.convexMeasureDef_656 sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ P q q₂ q'' Q _ _ _ _ R D o δ δ' S Λ e₀ MatrixLinearNs1250 S₁ h_step_hyp_30626 CoreArithmeticNs1070 s v hT _hc hSup h_step_hyp_2238
    hσ h_le_hyp_12162 h_le_hyp_10760 hgp hU h_mem_hyp_3974 h_step_hyp_40220 h_step_hyp_49656 deriv_card_coeff_prop_lem hQ hQl log_height_finrank_le_lem_62 h_step_hyp_52972 h_eq_hyp_8526 hle absDef_164 h_eq_hyp_1778 hs1 hsS hH hRS h_mem_hyp_3828
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have val_fld_1524 : 1 ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne r))
  have h_step_hyp_3296 : ∀ (a b : ℕ) [NeZero a], (a : ℝ) * sc.T ^ 4 ≤ b → Real.log a ≤ Real.log b := fun a b _ hab =>
    Real.log_le_log (hpos a) (le_trans (le_mul_of_one_le_right (hpos a).le val_fld_1524) hab)
  have h_log_hyp_164 : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := h_step_hyp_3296 (q₂ α) (q α) (h_step_hyp_49656 α)
    linarith [h_mem_hyp_3974 α]
  have h_log_hyp_396 : ∀ α, Real.log (q'' α) ≤ U + 30 * Real.log sc.T := fun α =>
    le_trans (h_step_hyp_3296 (q'' α) (q₂ α) (h_step_hyp_40220 α)) (h_log_hyp_164 α)
  have h_log_le_hyp_928 : ∀ α, zc ≤ Real.log (q₂ α) := fun α => le_trans (deriv_card_coeff_prop_lem α) (h_step_hyp_3296 (q'' α) (q₂ α) (h_step_hyp_40220 α))
  have hcell : ∀ (α : σ) (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
      ∃ ζ : ZmodLogZmodStruct w sc r (convexMeasureDef_770 h η P α), ConvexMeasureNs1482.AbsZmodStruct2 ζ := fun α r _ h1 h2 =>
    (hSup (P α) (h_step_hyp_2238 α)).2 r h1 h2
  choose h_step_hyp_50404 h_step_hyp_28172 using fun α => hcell α (q₂ α) (h_log_le_hyp_928 α) (h_log_hyp_164 α)
  choose h_step_hyp_56660 h_step_hyp_40630 using fun α => hcell α (q'' α) (deriv_card_coeff_prop_lem α) (h_log_hyp_396 α)
  have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (convexMeasureDef_770 h η P α)) ∧ Nonempty (w.ConvexMeasureNs1206 sc (Q α) (convexMeasureDef_770 h η P α)) :=
    fun Q _ _ h_le_hyp_5894 α =>
      ⟨(hSup (P α) (h_step_hyp_2238 α)).1 (Q α) (h_le_hyp_5894 α).1 (h_le_hyp_5894 α).2, (hSup (P α) (h_step_hyp_2238 α)).1 (Q α) (h_le_hyp_5894 α).1 (h_le_hyp_5894 α).2⟩
  obtain ⟨h_step_hyp_46950, hdist⟩ := ConvexMeasureNs1482.convex_measure_prop_of_log_card_lem_46 hT hσ h_le_hyp_12162 h_le_hyp_10760 (q := q) (D := q₂) (q' := q'') (Q := Q)
    (p := convexMeasureDef_770 h η P) (p' := convexMeasureDef_770 h η P) hgp hgp hU h_mem_hyp_3974 h_step_hyp_40220 h_step_hyp_49656 hQ hQl hex v h_step_hyp_52972 h_eq_hyp_8526 h_step_hyp_28172
    (hle h_step_hyp_50404 h_step_hyp_28172) absDef_164 h_step_hyp_40630
  have h_lt_hyp_1084 : 0 < S₁ := lt_of_lt_of_le (by norm_num) h_eq_hyp_1778.prop_fld_2148
  have h_lt_hyp_178 : 0 < h_step_hyp_30626 := lt_of_lt_of_le (one_div_pos.2 h_lt_hyp_1084) h_eq_hyp_1778.prop_fld_1112
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (s / h_step_hyp_30626) :=
    Real.log_nonneg ((one_le_div h_lt_hyp_178).2 (le_trans h_eq_hyp_1778.prop_fld_2226 hs1))
  have h_step_hyp_35234 : R ≤ S₁ := by nlinarith
  have h_step_hyp_37330 := PolynomialRingsNs52.log_prop_of_prod_lem_2 h_eq_hyp_1778 1 (by simpa using le_trans hs1 hsS) q'' hs1 hsS hH h_step_hyp_35234
    (by simpa using hRS) h_mem_hyp_3828 log_height_finrank_le_lem_62
  refine ⟨{ ζ := h_step_hyp_56660, good := h_step_hyp_40630, y := core_arithmetic_prop_of_inj_lem 1 q'' v, rat := ?_, sum_ne_zero_of_abs_lem := ?_ }, rfl, h_step_hyp_46950⟩
  · convert h_step_hyp_37330 using 2 <;> first | rfl | (push_cast; ring)
  · intro X hX
    have hd := hdist X hX
    have hcR : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
    have h_step_hyp_4904 : 0 ≤ IsSqrtExistsPred2 sc (∑ α, sumIntegralDef sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P α)) (Fintype.card σ) CoreArithmeticNs1070 δ δ'
        e₀ Λ S := le_trans (sq_nonneg _) hd
    rw [← Real.sqrt_mul (div_nonneg h_step_hyp_4904 hcR.le), div_mul_cancel₀ _ hcR.ne']
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hd)

end ArtinDedekindLSeries.CutOutInWeight
