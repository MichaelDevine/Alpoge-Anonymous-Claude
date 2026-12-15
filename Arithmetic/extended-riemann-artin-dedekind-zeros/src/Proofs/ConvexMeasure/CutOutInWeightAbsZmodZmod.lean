module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs986ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs986HelpersConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs986LogZmodLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

variable {σ : Type}

def IsAbsZmodZmodExistsPred2 {Q : σ → ℕ} {P : σ ⊕ σ → ℕ} (B : ∀ i, ZMod (Q i)) (X : ∀ s, ZMod (P s)) : ∀ i, ZMod (Q i) :=
  fun i => B i + ((X (Sum.inr i)).val : ZMod (Q i))

def IsAbsZmodPropPred10 {P : σ ⊕ σ → ℕ} {Q : σ → ℕ} (a : ∀ s, ZMod (P s)) (d : ∀ i, ZMod (Q i)) : ∀ s, ZMod (P s)
  | Sum.inl i => a (Sum.inl i)
  | Sum.inr i => a (Sum.inr i) + ((d i).val : ZMod _)

theorem log_zmod_le_lem_10 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → AbelianHeightsNs136} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ MatrixLinearNs1250 S₁ h_step_hyp_30626 s : ℝ} (θ : ℝ≥0) (u : ConvexMeasureNs1988 w (∀ α, ZMod (q α))),
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, (P' α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (convexMeasureDef_770 h η K α),
      MatrixLinearExpansionNs u (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ε * Real.sqrt (Fintype.card σ))) →
    (∀ α, lo ≤ Real.log (q α)) →
    WittSubspaceNs42 u R D o → ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η K) u lo U δ →
    (∀ ζ : ∀ α, ZmodLogZmodStruct w sc (q₁ α) (convexMeasureDef_770 h η P' α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le IsZmodZmodEqPred20 u (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (δ₁ * Real.sqrt (Fintype.card σ))) →
    TensorLiouvilleNs16 u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    ConvexMeasureStruct30 MatrixLinearNs1250 S₁ h_step_hyp_30626 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / h_step_hyp_30626)) + 20 ≤ S₁ → D ≤ MatrixLinearNs1250 / 10 ^ 9 →
    ∃ st : AbelianHeightsNs16 w sc h η (Sum.elim (convexMeasureDef_368 θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log MatrixLinearNs1250)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / h_step_hyp_30626)) + 20) (o + (20 + 4 * θ) * h_step_hyp_30626) (ε + ConvexMeasureNs1482.convexMeasureDef_656 sc),
      st.y = ConvexMeasureNs1482.IsZmodZmodPropPred10 θ qx u ∧
      (∀ (PolynomialRingsNs2192 : σ → ℕ) [∀ i, NeZero (PolynomialRingsNs2192 i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ PolynomialRingsNs2192 i) →
        (∀ i, lo ≤ Real.log (PolynomialRingsNs2192 i) ∧ Real.log (PolynomialRingsNs2192 i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.ConvexMeasureNs1206 sc (PolynomialRingsNs2192 i) (convexMeasureDef_770 h η P i),
          Le IsAbsZmodZmodExistsPred2 (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (J i).toArtinGaloisNs814.toConvexMeasureNs1988) st.y
            ((δ + ConvexMeasureNs1482.tendstoDef sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) ∧
      (∀ h_step_hyp_47706 : ∀ i, ZmodLogZmodStruct w sc (q₃ i) (convexMeasureDef_770 h η P i), (∀ i, ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_47706 i)) →
        Le IsAbsZmodPropPred10 st.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (h_step_hyp_47706 i).toConvexMeasureNs1988)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * artinGaloisDef_72 ((sc.T ^ 9)⁻¹) S +
              ConvexMeasureNs1482.tendstoDef sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * artinGaloisDef_72 (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨c₁, h₁⟩ := ConvexMeasureNs986.log_zmod_le_lem_16
  obtain ⟨c₂, h₂⟩ := ConvexMeasureNs986.log_zmod_le_lem_2
  obtain ⟨c₃, h₃⟩ := ConvexMeasureNs986.log_zmod_le_lem_14
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ MatrixLinearNs1250 S₁ h_step_hyp_30626 s θ u
    h_eq_hyp_9234 h_step_hyp_26258 h_step_hyp_59900 h_step_hyp_3970 h_step_hyp_43384 h_step_hyp_29422 h_step_hyp_50632 h_step_hyp_30636 h_step_hyp_50776 h_step_hyp_32394 h_eq_hyp_9562 h_step_hyp_1558 h_eq_hyp_1076 h_le_hyp_8908 h_step_hyp_8186 h_log_le_hyp_224 h_le_hyp_11580 h_log_le_hyp_322 h_log_le_hyp_876 h_step_hyp_17058 h_le_hyp_738 h_step_hyp_44138 h_step_hyp_54778 h_le_hyp_34 h_step_hyp_4588 mvpoly_poly_eq_lem_1986 h_step_hyp_36018 h_card_le_hyp_60 h_step_hyp_21982 h_step_hyp_30650 h_step_hyp_7984 polynomial_rings_le_lem_934 a32 h_step_hyp_9090 h_step_hyp_53708 h_step_hyp_1780 h_step_hyp_51270 polynomial_rings_eq_lem_4406 h_step_hyp_17110
  obtain ⟨st, hst⟩ := h₁ (max c₁ (max c₂ c₃)) (le_max_left _ _) θ u h_eq_hyp_9234 h_step_hyp_26258 h_step_hyp_59900 h_step_hyp_3970 h_step_hyp_43384 h_step_hyp_29422 h_step_hyp_50632 h_step_hyp_30636 h_step_hyp_50776 h_step_hyp_32394 h_eq_hyp_9562 h_step_hyp_1558 h_eq_hyp_1076 h_le_hyp_8908 h_step_hyp_8186 h_log_le_hyp_224 h_le_hyp_11580 h_log_le_hyp_322 h_log_le_hyp_876 h_step_hyp_17058 h_le_hyp_738 h_step_hyp_44138 h_step_hyp_54778 h_le_hyp_34 h_step_hyp_4588 mvpoly_poly_eq_lem_1986 h_step_hyp_36018 h_card_le_hyp_60 h_step_hyp_21982 h_step_hyp_30650 h_step_hyp_7984 polynomial_rings_le_lem_934 a32 h_step_hyp_9090 h_step_hyp_53708 h_step_hyp_1780 h_step_hyp_51270 polynomial_rings_eq_lem_4406 h_step_hyp_17110
  refine ⟨st, hst, ?_, ?_⟩
  · rw [hst]
    exact h₂ (max c₁ (max c₂ c₃)) ((le_max_left _ _).trans (le_max_right _ _)) θ u h_eq_hyp_9234 h_step_hyp_26258 h_step_hyp_59900 h_step_hyp_3970 h_step_hyp_43384 h_step_hyp_29422 h_step_hyp_50632 h_step_hyp_30636 h_step_hyp_50776 h_step_hyp_32394 h_eq_hyp_9562 h_step_hyp_1558 h_eq_hyp_1076 h_le_hyp_8908 h_step_hyp_8186 h_log_le_hyp_224 h_le_hyp_11580 h_log_le_hyp_322 h_log_le_hyp_876 h_step_hyp_17058 h_le_hyp_738 h_step_hyp_44138 h_step_hyp_54778 h_le_hyp_34 h_step_hyp_4588 h_step_hyp_36018 h_card_le_hyp_60 h_step_hyp_21982 h_step_hyp_30650 h_step_hyp_7984 polynomial_rings_le_lem_934 a32 h_step_hyp_9090 h_step_hyp_53708 h_step_hyp_1780 h_step_hyp_51270 h_step_hyp_17110
  · rw [hst]
    exact h₃ (max c₁ (max c₂ c₃)) ((le_max_right _ _).trans (le_max_right _ _)) θ u h_eq_hyp_9234 h_step_hyp_26258 h_step_hyp_59900 h_step_hyp_3970 h_step_hyp_43384 h_step_hyp_29422 h_step_hyp_50632 h_step_hyp_30636 h_step_hyp_50776 h_step_hyp_32394 h_eq_hyp_9562 h_step_hyp_1558 h_eq_hyp_1076 h_le_hyp_8908 h_step_hyp_8186 h_log_le_hyp_224 h_le_hyp_11580 h_log_le_hyp_322 h_log_le_hyp_876 h_step_hyp_17058 h_le_hyp_738 h_step_hyp_44138 h_step_hyp_54778 h_le_hyp_34 h_step_hyp_4588 h_step_hyp_36018 h_card_le_hyp_60 h_step_hyp_21982 h_step_hyp_30650 h_step_hyp_7984 polynomial_rings_le_lem_934 a32 h_step_hyp_9090 h_step_hyp_53708 h_step_hyp_1780 h_step_hyp_51270 h_step_hyp_17110

end ArtinDedekindLSeries.CutOutInWeight
