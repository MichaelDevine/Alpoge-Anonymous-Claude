module
public import Proofs.Measure.MeasurableMeasureZmodLe24
public import Proofs.Measure.MeasureIntegralPrimeEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime]

theorem aux_lem_15336 (hW : auxDef_5356) : IsOpen (aux_decl_165 p) := by
  rw [hW.1 p]
  exact isOpen_Ioo

theorem lt_of_measurable_lem (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ V, IsOpen V ∧ U ⊆ V ∧ V ⊆ aux_decl_165 p ∧ (measureEnnrealDef p).real (V \ U) < ρ := by
  haveI := aux_sym_4249.AuxNs4096.AuxStruct177.aux_lem_2555 (p := p)
  obtain ⟨V₀, h_step_35211, h_step_47763, -, hlt⟩ :=
    hU.exists_isOpen_diff_lt (μ := measureEnnrealDef p) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hρ).ne'
  refine ⟨V₀ ∩ aux_decl_165 p, h_step_47763.inter (aux_lem_15336 hW), fun x hx => ⟨h_step_35211 hx, hUI hx⟩, Set.inter_subset_right, ?_⟩
  have hle : measureEnnrealDef p ((V₀ ∩ aux_decl_165 p) \ U) ≤ measureEnnrealDef p (V₀ \ U) :=
    measure_mono (Set.diff_subset_diff_left Set.inter_subset_left)
  exact ENNReal.toReal_lt_of_lt_ofReal (hle.trans_lt hlt)

theorem le_of_measurable_lem_7 (hW : auxDef_5356) {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (h_step_51990 : V ⊆ aux_decl_165 p) :
    aux_decl_804 p (aux_sym_9676 V) (aux_sym_9676 U) ≤ (p : ℝ) ^ 2 * (measureEnnrealDef p).real (V \ U) ∧
      aux_decl_804 p (aux_sym_9676 U) (aux_sym_9676 V) ≤ (p : ℝ) ^ 2 * (measureEnnrealDef p).real (V \ U) := by
  haveI := aux_sym_4249.AuxNs4096.AuxStruct177.aux_lem_2555 (p := p)
  have aux_sym_2202 : ∀ μ, ((aux_sym_9676 V μ : ℝ) - aux_sym_9676 U μ) ^ 2 ≤ (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ := by
    intro μ
    by_cases hμU : μ ∈ U
    · have h_step_48129 := hUV hμU
      rw [Set.indicator_of_notMem fun h => h.2 hμU]
      unfold aux_sym_9676
      rw [Set.indicator_of_mem hμU, Set.indicator_of_mem h_step_48129]
      simp
    · by_cases h_step_48129 : μ ∈ V
      · rw [Set.indicator_of_mem (show μ ∈ V \ U from ⟨h_step_48129, hμU⟩)]
        unfold aux_sym_9676
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_mem h_step_48129]
        have h1 := aux_lt_lem_227 hW (h_step_51990 h_step_48129)
        rw [Real.coe_toNNReal _ (by linarith [h1.1])]
        simp only [NNReal.coe_zero, sub_zero]
        nlinarith [h1.1, h1.2]
      · rw [Set.indicator_of_notMem fun h => h_step_48129 h.1]
        unfold aux_sym_9676
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_notMem h_step_48129]
        simp
  have hint : Integrable ((V \ U).indicator fun _ => (p : ℝ) ^ 2) (measureEnnrealDef p) :=
    (integrable_const _).indicator (hV.diff hU)
  have aux_sym_1515 : ∫ μ, (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ ∂measureEnnrealDef p = (p : ℝ) ^ 2 * (measureEnnrealDef p).real (V \ U) := by
    rw [integral_indicator_const _ (hV.diff hU), smul_eq_mul, mul_comm]
  constructor
  · unfold aux_decl_804
    rw [← aux_sym_1515]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall aux_sym_2202)
  · unfold aux_decl_804
    rw [← aux_sym_1515]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall fun μ => ?_)
    show ((aux_sym_9676 U μ : ℝ) - aux_sym_9676 V μ) ^ 2 ≤ _
    rw [show ((aux_sym_9676 U μ : ℝ) - aux_sym_9676 V μ) ^ 2 = ((aux_sym_9676 V μ : ℝ) - aux_sym_9676 U μ) ^ 2 by ring]
    exact aux_sym_2202 μ

theorem nnreal_card_le_of_zmod_lem_2 {N : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N.card) :
    (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h1 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [← NNReal.coe_le_coe, NNReal.coe_sub h1]
  have aux_sym_9068 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) aux_sym_9068
  push_cast
  linarith

variable {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {m : ℕ} {U : Set ℝ}

theorem nnreal_card_eq_of_zmod_lem (hW : auxDef_5356) {V : Set ℝ} (hV : IsOpen V) (h_step_51990 : V ⊆ aux_decl_165 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    aux_sym_312 p N (zmodNnrealDef_5 S n m (aux_sym_9676 V) E₁ E₂) s = (N.card : ℝ≥0) • zmodNnrealDef_23 S n m (N.card : ℝ≥0)⁻¹ (aux_sym_9676 V) E₁ E₂ s := by
  have hε := nnreal_card_le_of_zmod_lem_2 hk
  have aux_sym_3785 : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  refine AuxNs2241.aux_eq_lem_10796 ?_ (nnreal_card_le_of_zmod_lem S hW hV h_step_51990 hm hk hE s)
  have aux_sym_10764 := card_le_of_measurable_zmod_lem_2 S hW hV.measurableSet h_step_51990 hm hk hE s
  rw [← eq_of_zmod_nnreal_lem_4 S V aux_sym_3785 s, nnreal_of_measurable_zmod_lem S hW hV.measurableSet h_step_51990 hm hε hE (N.card : ℝ≥0) s]
  refine aux_sym_10764.trans (le_of_eq ?_)
  have aux_sym_6142 : (N.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
    exact this.ne'
  rw [NNReal.coe_sub aux_sym_3785]
  push_cast
  field_simp
  ring

theorem le_of_zmod_lem_31 (hW : auxDef_5356) (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 ((N.card : ℝ≥0) • zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 ≤
      aux_sym_6129 (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) s)
        ((N.card : ℝ≥0) • zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) := by
  have hε := nnreal_card_le_of_zmod_lem_2 hk
  have aux_sym_3785 : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  have aux_sym_6142 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have h_step_22266 := of_measurable_lem_50 hW hU hUI
  have key : aux_sym_312 p N (zmodNnrealDef_5 S n m (aux_sym_9676 U) E₁ E₂) s =
      (N.card : ℝ≥0) • zmodNnrealDef_23 S n m (N.card : ℝ≥0)⁻¹ (aux_sym_9676 U) E₁ E₂ s := by
    refine eq_of_forall_dist_le fun δ hδ => ?_
    set ρ : ℝ := (δ / (2 * N.card)) ^ 2 / (2 * m + 2) with h_step_44124
    have hρ : 0 < ρ := by positivity
    have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have := (Fact.out : p.Prime).pos
      positivity
    obtain ⟨V, hVo, hUV, h_step_51990, h_step_6005⟩ := lt_of_measurable_lem hW hU hUI (div_pos hρ hp0)
    obtain ⟨h_step_6943, h_step_19824⟩ := le_of_measurable_lem_7 hW hU hVo.measurableSet hUV h_step_51990
    have h_step_41736 : (p : ℝ) ^ 2 * (measureEnnrealDef p).real (V \ U) ≤ ρ := by
      rw [lt_div_iff₀ hp0] at h_step_6005
      linarith
    have h_step_43406 := of_measurable_lem_50 hW hVo.measurableSet h_step_51990
    have hb : 0 ≤ δ / (2 * N.card) := by positivity
    have h_step_46986 : (2 * m + 2) * ρ = (δ / (2 * N.card)) ^ 2 := by
      rw [h_step_44124]
      field_simp
    have aux_sym_9320 : ∀ v, dist (zmodNnrealDef_5 S n m (aux_sym_9676 U) E₁ E₂ v) (zmodNnrealDef_5 S n m (aux_sym_9676 V) E₁ E₂ v) ≤ δ / (2 * N.card) := by
      intro v
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [dist_eq_of_zmod_nnreal_lem S h_step_22266 h_step_43406 hm hE v, ← h_step_46986]
      have h0 : 0 ≤ aux_decl_804 p (aux_sym_9676 U) (aux_sym_9676 V) := integral_nonneg fun _ => sq_nonneg _
      nlinarith [h_step_19824, h_step_41736]
    have h_step_431 : dist (zmodNnrealDef_23 S n m (N.card : ℝ≥0)⁻¹ (aux_sym_9676 V) E₁ E₂ s)
        (zmodNnrealDef_23 S n m (N.card : ℝ≥0)⁻¹ (aux_sym_9676 U) E₁ E₂ s) ≤ δ / (2 * N.card) := by
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [dist_nnreal_of_zmod_lem_2 S h_step_43406 h_step_22266 hm aux_sym_3785 hE s, ← h_step_46986]
      have h0 : 0 ≤ aux_decl_804 p (aux_sym_9676 V) (aux_sym_9676 U) := integral_nonneg fun _ => sq_nonneg _
      have e1 : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast tsub_le_self
        nlinarith [NNReal.coe_nonneg (1 - (N.card : ℝ≥0)⁻¹)]
      have e2 : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast aux_sym_3785
        nlinarith [NNReal.coe_nonneg (N.card : ℝ≥0)⁻¹]
      nlinarith [h_step_6943, h_step_41736]
    calc dist (aux_sym_312 p N (zmodNnrealDef_5 S n m (aux_sym_9676 U) E₁ E₂) s)
          ((N.card : ℝ≥0) • zmodNnrealDef_23 S n m (N.card : ℝ≥0)⁻¹ (aux_sym_9676 U) E₁ E₂ s)
        ≤ dist (aux_sym_312 p N (zmodNnrealDef_5 S n m (aux_sym_9676 U) E₁ E₂) s) (aux_sym_312 p N (zmodNnrealDef_5 S n m (aux_sym_9676 V) E₁ E₂) s) +
            dist (aux_sym_312 p N (zmodNnrealDef_5 S n m (aux_sym_9676 V) E₁ E₂) s)
              ((N.card : ℝ≥0) • zmodNnrealDef_23 S n m (N.card : ℝ≥0)⁻¹ (aux_sym_9676 U) E₁ E₂ s) := dist_triangle _ _ _
      _ ≤ ∑ _v ∈ N, δ / (2 * N.card) + (N.card : ℝ≥0) * (δ / (2 * N.card)) := by
          refine add_le_add ((AuxNs5099.dist_sum_le_lem_34 N s).trans (Finset.sum_le_sum fun v _ => aux_sym_9320 v)) ?_
          rw [nnreal_card_eq_of_zmod_lem S hW hVo h_step_51990 hm hk hE s, aux_sym_10020.dist_eq_of_nnreal_lem]
          exact mul_le_mul_of_nonneg_left h_step_431 (NNReal.coe_nonneg _)
      _ = δ := by
          rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_natCast]
          field_simp
          ring
  rw [← eq_of_zmod_nnreal_lem_4 S U aux_sym_3785 s] at key
  have aux_sym_4918 : aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := key
  rw [aux_sym_4918, aux_sym_2604]

end aux_sym_9833.Cone
