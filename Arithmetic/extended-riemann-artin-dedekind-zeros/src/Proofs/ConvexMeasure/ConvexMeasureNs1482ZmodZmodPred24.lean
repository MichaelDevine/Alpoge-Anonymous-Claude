module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
import Proofs.ConvexMeasure.ConvexMeasureNs508ZmodEq38
import Proofs.ConvexMeasure.ConvexMeasureNs1060ZmodEq946
import Proofs.ConvexMeasure.ConvexMeasureNs1060PiZmodEq1066
import Proofs.ConvexMeasure.ConvexMeasureNs1932ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def IsZmodZmodPropPred24 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    ConvexMeasureNs1988 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  card_prop_lem_8 θ (convex_measure_prop_lem_130 θ Prod.fst (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' y)))

instance h_step_hyp_27012 (s : σ ⊕ σ) : NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def IsZmodZmodPropPred10 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    ConvexMeasureNs1988 w (∀ s : σ ⊕ σ, ZMod (Sum.elim q q' s)) :=
  tensorLiouvilleDef_10 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (MatrixLinearNs370.convex_measure_eq_lem_4216 _)
    (IsZmodZmodPropPred24 θ q' y)

private theorem zmod_eq_lem_626 (θ : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    IsZmodZmodPropPred26 θ q' y = convex_measure_prop_lem_130 θ Prod.snd (tensorLiouvilleDef_10 (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => IsZmodZmodEqPred20 a.1 a.2)
      (ConvexMeasureNs508.zmod_eq_lem_38 q') y) := rfl

theorem MatrixLinearExpansionNs.IsZmodZmodPropPred24 (θ : ℝ≥0) {y y' : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {e : ℝ} (h : MatrixLinearExpansionNs y y' e) :
    MatrixLinearExpansionNs (ConvexMeasureNs1482.IsZmodZmodPropPred24 θ q' y) (ConvexMeasureNs1482.IsZmodZmodPropPred24 θ q' y') e := by
  have h1 : MatrixLinearExpansionNs (IsZmodZmodPropPred26 θ q' y) (IsZmodZmodPropPred26 θ q' y') e := by
    rw [zmod_eq_lem_626, zmod_eq_lem_626]
    exact MatrixLinearExpansionNs.convex_measure_prop_lem_130 θ Prod.snd (MatrixLinearExpansionNs.tensorLiouvilleDef_10 _ h)
  exact MatrixLinearExpansionNs.card_prop_lem_8 θ (MatrixLinearExpansionNs.convex_measure_prop_lem_130 θ Prod.fst (MatrixLinearExpansionNs.ideal_exists_lem 2 Prod.fst Prod.snd h1))

theorem log_prop_of_prod_lem_10 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (IsZmodZmodPropPred24 θ q' y) (R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + (20 + 4 * θ) * δ) := by
  have hro : ConvexMeasureNs508.ConvexMeasureNs326 S S₁ δ := ⟨hr.prop_fld_2148, hr.prop_fld_560,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.prop_fld_2148]) (by linarith [hr.prop_fld_2148])) hr.prop_fld_1112, hr.prop_fld_2226, hr.coeff_nat_deg_sum_iff_lem⟩
  intro V hV
  obtain ⟨h1, h_step_hyp_1134, hS, prop_fld_1244, hinv, val_fld_1682, -⟩ := hro.core_arithmetic_exists_lem_20
  have hδ := hr.prop_fld_1112
  have hδ1 := hr.prop_fld_2226
  have diff_on_diff_exists_lem_8 := hro.log_le_lem_222
  have h4 := hro.log_le_lem_588
  have hS₁ := hr.prop_fld_2148
  have h_coeff_eq_hyp_48 := convex_measure_eq_lem_5558 (ConvexMeasureNs508.zmod_eq_lem_38 (q := q) q') V hV
  have hV1 : MatrixLinearNs1134 fun o => (V o).1 := convex_measure_eq_lem_5558 matrix_linear_eq_lem_9628 V hV
  have hV2 : MatrixLinearNs1134 fun o => (V o).2 := convex_measure_eq_lem_5558 matrix_linear_eq_lem_9380 V hV
  have polynomial_rings_eq_lem_774 := ConvexMeasureNs508.prod_le_lem_100 q
  have h_step_hyp_41626 := ConvexMeasureNs508.prod_le_lem_100 q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have h_le_hyp_9356 : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg polynomial_rings_eq_lem_774
  have h_log_eq_hyp_10 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg h_step_hyp_41626
  have val_fld_588 : Loc fun o => (V o).1 := hV.1.comp Prod.fst
  have hZ2 : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h_cont_hyp_184 : H (fun o => (V o).1) ≤ s ^ 2 := by
    rw [MatrixLinearNs1134.H hV1, ConvexMeasureNs508.card_prod_zmod_eq_lem]
    linarith
  have h_le_hyp_1604 : H (fun o => (V o).2) ≤ s ^ 2 := by
    rw [MatrixLinearNs1134.H hV2, ConvexMeasureNs508.card_prod_zmod_eq_lem]
    linarith
  have val_fld_5230 : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ s ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, ConvexMeasureNs508.card_prod_zmod_eq_lem, ConvexMeasureNs508.card_prod_zmod_eq_lem]
    exact hH
  have h_step_hyp_22640 : 0 ≤ Real.log (s / δ) := Real.log_nonneg (by rw [le_div_iff₀ prop_fld_1244]; linarith)
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have h_le_hyp_14838 : 0 ≤ (θ : ℝ) * s := mul_nonneg h_ne_zero_hyp_2022 (by linarith)
  have h_le_hyp_3470 : 0 ≤ (θ : ℝ) * s * Real.log (s / δ) := mul_nonneg h_le_hyp_14838 h_step_hyp_22640
  have h_step_hyp_41104 : 0 ≤ s * Real.log (s / δ) := mul_nonneg (by linarith) h_step_hyp_22640
  have h_step_hyp_50992 : 0 ≤ (θ : ℝ) * δ := mul_nonneg h_ne_zero_hyp_2022 prop_fld_1244.le
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h_le_hyp_6070 : δ / 8 ≤ 1 := by linarith
  have h_mem_hyp_4296 : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) h_step_hyp_1134) hη
  have core_arithmetic_eq_lem_23628 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_step_hyp_6958 : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := ConvexMeasureNs508.log_prop_lem_16 hro (h _ h_coeff_eq_hyp_48) hR (by linarith) θ hθ hZ2 hs hs₁ h_le_hyp_1604 h_mem_hyp_4296 h_le_hyp_6070
  have hA2 := ConvexMeasureNs508.log_prop_lem_16 hro hA1 (by linarith) (by linarith) 2 h_step_hyp_6958 val_fld_588 hs hs₁ h_cont_hyp_184 h_mem_hyp_4296 h_le_hyp_6070
  rw [h2] at hA2
  have val_fld_2980 := ConvexMeasureNs508.log_prop_lem_16 hro hA2 (by linarith) (by linarith) 2 h_step_hyp_6958 hZ2 hs hs₁ h_le_hyp_1604 h_mem_hyp_4296 h_le_hyp_6070
  rw [h2] at val_fld_2980
  have hfix := (convex_measure_prop_lem_130 2 Prod.snd (convex_measure_prop_lem_130 2 Prod.fst (IsZmodZmodPropPred26 θ q' y))).fix V hV
  have val_fld_5760 := ConvexMeasureNs508.log_prop_of_card_lem hro hη h_le_hyp_6070 hV hfix 2 h_step_hyp_6958 hs hs₁ val_fld_5230 val_fld_2980 (by rw [h2]; linarith) (by linarith)
  rw [h2] at val_fld_5760
  have val_fld_918 := ConvexMeasureNs508.log_prop_lem_16 hro val_fld_5760 (by linarith) (by linarith) θ hθ val_fld_588 hs hs₁ h_cont_hyp_184 h_mem_hyp_4296 h_le_hyp_6070
  have h_eq_hyp_4604 := (convex_measure_prop_lem_130 θ Prod.fst (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' y))).fix V hV
  have h_le_hyp_15290 := ConvexMeasureNs508.log_prop_of_card_lem hro hη h_le_hyp_6070 hV h_eq_hyp_4604 θ hθ hs hs₁ val_fld_5230 val_fld_918 (by linarith) (by linarith)
  exact CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ h_le_hyp_15290 (by linarith) (by linarith) (by linarith)

theorem convex_measure_prop_of_log_sum_lem {θ : ℝ≥0} (hθ : θ ≤ 1) {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : TensorLiouvilleNs16 y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    TensorLiouvilleNs16 (IsZmodZmodPropPred24 θ q' y) S (Λ + 20) e := by
  have coeff_ne_zero_of_val_lem : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [ConvexMeasureNs508.card_prod_zmod_eq_lem, Real.log_prod (coeff_ne_zero_of_val_lem q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [ConvexMeasureNs508.card_prod_zmod_eq_lem, Real.log_prod (coeff_ne_zero_of_val_lem q')]
    exact hq'
  have h1 : TensorLiouvilleNs16 (IsZmodZmodPropPred26 θ q' y) S (Λ + 2 * θ) e := by
    rw [zmod_eq_lem_626]
    exact convex_measure_prop_of_log_card_lem_44 θ Prod.snd hc' (convex_measure_prop_lem_1650 _ h)
  have h2 : TensorLiouvilleNs16 (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' y)) S (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    convex_measure_eq_lem_5460 2 (convex_measure_prop_of_log_card_lem_44 2 Prod.snd hc' (convex_measure_prop_of_log_card_lem_44 2 Prod.fst hc h1))
  have h3 := convex_measure_eq_lem_5460 θ (convex_measure_prop_of_log_card_lem_44 θ Prod.fst hc h2)
  refine convex_measure_prop_lem_278 h3 ?_ le_rfl
  have h_le_hyp_10488 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

theorem card_le_lem_336 : ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → IsTendstoEqPred20 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (a α)) (h_step_hyp_55514 : ∀ α, ZmodLogZmodStruct w sc (q α) fun m μ => min (a α m μ) θ)
      (h_step_hyp_50368 : ∀ α, ZmodLogZmodStruct w sc (q' α) fun m μ => a α m μ - θ)
      (h_step_hyp_38028 : ∀ α, ZmodLogZmodStruct w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, AbsZmodStruct2 (ζ α)) → (∀ α, AbsZmodStruct2 (h_step_hyp_55514 α)) → (∀ α, AbsZmodStruct2 (h_step_hyp_50368 α)) → (∀ α, AbsZmodStruct2 (h_step_hyp_38028 α)) →
    ∀ (h_step_hyp_44986 : ∀ α, ZmodLogZmodStruct w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (h_step_hyp_16724 : ∀ α, ZmodLogZmodStruct w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (h_step_hyp_49226 : ∀ α, ZmodLogZmodStruct w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, AbsZmodStruct2 (h_step_hyp_44986 α)) → (∀ α, AbsZmodStruct2 (h_step_hyp_16724 α)) → (∀ α, AbsZmodStruct2 (h_step_hyp_49226 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (a α)) ∧ Nonempty (w.ConvexMeasureNs1206 sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.ConvexMeasureNs1206 sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    MatrixLinearExpansionNs (IsZmodZmodPropPred24 θ q' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))
      (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988))
      (convexMeasureDef_656 sc * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ h_ne_zero_hyp_2022 h_le_hyp_10488 hT hσ ζ h_step_hyp_55514 h_step_hyp_50368 h_step_hyp_38028 hζ h_step_hyp_7920 h_step_hyp_28466 h_step_hyp_43496 h_step_hyp_44986 h_step_hyp_16724 h_step_hyp_49226 h_step_hyp_25536 h_step_hyp_48780 h_step_hyp_51512 hq hQ
    h_step_hyp_55370 matrix_eq_zero_lem_168 h_step_hyp_25520 Q₂ _ hQ₂ h_log_le_hyp_482 h_step_hyp_43068
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : (0 : ℝ) ≤ tendstoDef sc 3 := Real.rpow_nonneg val_fld_2864 _
  have key := ConvexMeasureNs1060.convex_measure_prop_of_zmod_lem_200 (w := w) θ (F := fun α => (ζ α).toConvexMeasureNs1988) (G := fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988)
    (H := fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988) (e := fun _ => tendstoDef sc 3) (fun _ => he0)
    (fun α _ _ h_eq_hyp_4346 => ConvexMeasureNs1060.convex_measure_prop_of_log_lem_80 h_ne_zero_hyp_2022 h_le_hyp_10488 hT (hQ α) (h_step_hyp_55370 α) (hq α) (matrix_eq_zero_lem_168 α).1.some (matrix_eq_zero_lem_168 α).2.1.some
      (matrix_eq_zero_lem_168 α).2.2.some (h_step_hyp_25520 α).1.some (h_step_hyp_25520 α).2.1.some (h_step_hyp_25520 α).2.2.some (hQ₂ α) (h_log_le_hyp_482 α) (h_step_hyp_43068 α).some
      (hζ α) (h_step_hyp_7920 α) (h_step_hyp_28466 α) (h_step_hyp_43496 α) (h_step_hyp_25536 α) (h_step_hyp_48780 α) (h_step_hyp_51512 α) h_eq_hyp_4346)
  have hsq : √(∑ _α : σ, tendstoDef sc 3 ^ 2) = convexMeasureDef_656 sc * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he0, convexMeasureDef_656, mul_comm]
  rw [← hsq]
  exact key

theorem convex_measure_prop_of_log_card_lem_18 {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : IsTendstoEqPred20 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (h_ne_zero_hyp_2022 : (sc.T)⁻¹ ≤ θ) (hp : ∀ α m μ, p α m μ ≤ 1) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (h_mem_hyp_3974 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p α)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : ZmodLogZmodStruct w sc (q' α) (fun m μ => p α m μ - θ), AbsZmodStruct2 ζ)
    (h : ArtinGaloisMemNs2 sc p y lo U δ) :
    ArtinGaloisMemNs2 sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ) (IsZmodZmodPropPred10 θ q' y) lo
      (U - 10 * Real.log sc.T) (δ + tendstoDef sc 4) := by
  exact ConvexMeasureNs1932.convex_measure_prop_of_log_card_lem_78 hT hσ hU hθ h_ne_zero_hyp_2022 hq h_mem_hyp_3974 y hex h

end ArtinDedekindLSeries.ConvexMeasureNs1482
