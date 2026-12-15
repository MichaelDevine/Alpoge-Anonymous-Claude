module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.ConvexMeasureNs1464CombinatoricsGraphEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphCountiCountingCardZmodEq
public import Proofs.ConvexMeasure.ConvexMeasureNs230ZmodZmodEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {q₁ q₁' : σ → ℕ} [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def IsZmodZmodPropPred36 (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
    (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (IsZmodZmodEqPred20 a.1 d.1, IsZmodZmodEqPred20 a.2 d.2)

theorem convex_measure_prop_of_zmod_lem_228 (θ : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (η : ConvexMeasureNs1988 w (∀ α, ZMod (q₁ α))) {δ : ℝ}
    (h : Le IsZmodZmodEqPred20 y η δ) (hT : IsTendstoEqPred20 sc) :
    Le IsZmodZmodEqPred20 (card_prop_lem_8 θ y) (card_prop_lem_8 θ η) (δ + tendstoDef sc 3) := by
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have h_sum_hyp_8 : 0 ≤ tendstoDef sc 3 := by
    unfold tendstoDef
    exact Real.rpow_nonneg val_fld_2864 _
  exact polynomial_rings_prop_lem_1776 (convex_measure_prop_lem_1688 h θ) (by linarith)

theorem convex_measure_le_lem_128 (hT : IsTendstoEqPred20 sc) : 0 ≤ (sc.T ^ 9)⁻¹ ∧ (sc.T ^ 9)⁻¹ ≤ 1 ∧ 0 ≤ tendstoDef sc 3 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := le_trans zero_le_one val_fld_5822
  refine ⟨inv_nonneg.mpr (pow_nonneg val_fld_2864 9), inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822), ?_⟩
  unfold tendstoDef
  exact Real.rpow_nonneg val_fld_2864 _

theorem convex_measure_prop_of_card_zmod_lem_32 (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (η : ConvexMeasureNs1988 w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le IsZmodZmodEqPred20 y η δ) (absDef_164 : TensorLiouvilleNs16 y S Λ e) (hT : IsTendstoEqPred20 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (h_step_hyp_27734 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (h_step_hyp_48930 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le IsZmodZmodEqPred20 (core_arithmetic_prop_of_inj_lem 1 q' y) (core_arithmetic_prop_of_inj_lem 1 q₁' η) (δ + e + Λ * artinGaloisDef_72 ((sc.T ^ 9)⁻¹) S + tendstoDef sc 3) := by
  obtain ⟨h0, h1, h_sum_hyp_8⟩ := convex_measure_le_lem_128 hT
  exact polynomial_rings_prop_lem_1776 (ConvexMeasureNs1464.convex_measure_prop_of_card_zmod_lem_30 h absDef_164 h0 h1
    (CombinatoricsGraphCountingNs.card_zmod_exists_lem_6 (q := q) hT hσ h_step_hyp_27734 h_step_hyp_48930)) (by linarith)

theorem convex_measure_prop_of_card_zmod_lem_6 (θ : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (η : ConvexMeasureNs1988 w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le IsZmodZmodEqPred20 y η δ) (absDef_164 : TensorLiouvilleNs16 y S Λ e) (hT : IsTendstoEqPred20 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (h_step_hyp_27734 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (h_step_hyp_48930 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le IsZmodZmodEqPred20 (IsZmodZmodPropPred38 θ q' y) (IsZmodZmodPropPred38 θ q₁' η) (δ + e + Λ * artinGaloisDef_72 ((sc.T ^ 9)⁻¹) S + tendstoDef sc 3) := by
  obtain ⟨h0, h1, h_sum_hyp_8⟩ := convex_measure_le_lem_128 hT
  exact polynomial_rings_prop_lem_1776 (ConvexMeasureNs1464.convex_measure_prop_of_card_zmod_lem θ h absDef_164 h0 h1
    (CombinatoricsGraphCountingNs.card_zmod_exists_lem_8 (q := q) hT hσ h_step_hyp_27734 h_step_hyp_48930)) (by linarith)

theorem convex_measure_prop_of_card_zmod_lem_42 (θ : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (η : ConvexMeasureNs1988 w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le IsZmodZmodEqPred20 y η δ) (absDef_164 : TensorLiouvilleNs16 y S Λ e) (hT : IsTendstoEqPred20 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (h_step_hyp_27734 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (h_step_hyp_48930 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le IsZmodZmodPropPred36 (IsZmodZmodPropPred24 θ q' y) (IsZmodZmodPropPred24 θ q₁' η) (δ + e + Λ * artinGaloisDef_72 ((sc.T ^ 9)⁻¹) S + tendstoDef sc 3) := by
  obtain ⟨h0, h1, h_sum_hyp_8⟩ := convex_measure_le_lem_128 hT
  exact polynomial_rings_prop_lem_1776 (ConvexMeasureNs1464.convex_measure_prop_of_card_zmod_lem_56 θ h absDef_164 h0 h1
    (CombinatoricsGraphCountingNs.card_zmod_exists_lem_8 (q := q) hT hσ h_step_hyp_27734 h_step_hyp_48930)) (by linarith)

theorem convex_measure_prop_of_log_card_lem_6 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (a α)) (ζ' : ∀ α, ZmodLogZmodStruct w sc (q' α) (a α)) (hζ : ∀ α, AbsZmodStruct2 (ζ α))
    (hζ' : ∀ α, AbsZmodStruct2 (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (a α)) :
    MatrixLinearExpansionNs (IsZmodZmodPropPred24 θ q' (convex_measure_prop_lem_130 θ id (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)))
      (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_2316 θ) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988)) (tendstoDef sc 3 * √(Fintype.card σ)) :=
  ConvexMeasureNs230.convex_measure_prop_of_log_card_lem_6 hθ₀ hθ hT hσ ζ ζ' hζ hζ' hq hQ h_step_hyp_55370 _J

end ArtinDedekindLSeries.ConvexMeasureNs1482
