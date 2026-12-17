module
public import Proofs.Measure.MeasurableMeasureZmod68

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs6175
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {N : Finset (OnePoint (ZMod p))} {n : ℕ}
  {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ} {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem card_sum_le_lem_74 (H : ZmodNnrealCardStruct N n a c U ω) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) (j : ℕ) :
    finsetSumDef_5 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (zmodNnrealFinsetDef_13 N (a - c) j μ : ℝ)) (fun j => (nnrealSumDef_14 U (zmodNnrealCardDef N n ω) j μ : ℝ)) (j + 1) ≤ finsetSumDef_5 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (zmodNnrealFinsetDef_13 N (a - c) j μ : ℝ)) (fun j => (nnrealSumDef_14 U (zmodNnrealCardDef N n ω) j μ : ℝ)) j ∧
      0 ≤ finsetSumDef_5 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (zmodNnrealFinsetDef_13 N (a - c) j μ : ℝ)) (fun j => (nnrealSumDef_14 U (zmodNnrealCardDef N n ω) j μ : ℝ)) j := by
  have hμ1 := aux_lt_lem_1033 H.hW hμ
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast H.hk
  have h_step_55153 : ∀ j, (1 - 2 * (N.card : ℝ)⁻¹) * (nnrealSumDef_14 U (zmodNnrealCardDef N n ω) j μ : ℝ) = zmodNnrealFinsetDef_13 N (a - c) j μ := by
    intro j
    rw [← nnreal_card_eq_lem_3 N H.hk, ← NNReal.coe_mul, nnreal_card_eq_lem_5 H j hμ]
  have h_step_51854 : ∀ j, (nnrealSumDef_14 U (zmodNnrealCardDef N n ω) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
    intro j
    have hb := card_sum_le_of_zmod_lem_2 N (a - c) j (by linarith : (0 : ℝ) < μ) H.hk
    have hs : ∑ v ∈ N, (((a - c) v j μ : ℝ≥0) : ℝ) = ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      show ((a v j μ - c v j μ : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_sub ((H.hac v j μ hμ).1)]
    rw [hs] at hb
    have e := h_step_55153 j
    have h_step_17142 : (0 : ℝ) < N.card := by linarith
    have e2 : (N.card : ℝ) * (zmodNnrealFinsetDef_13 N (a - c) j μ : ℝ) = (N.card - 2) * (nnrealSumDef_14 U (zmodNnrealCardDef N n ω) j μ : ℝ) := by
      rw [← e]
      field_simp
    rw [e2] at hb
    exact le_of_mul_le_mul_left hb (by linarith)
  have hz : ∀ j, n ≤ j → (∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) = 0 ∧ (zmodNnrealFinsetDef_13 N (a - c) j μ : ℝ) = 0 ∧
      (nnrealSumDef_14 U (zmodNnrealCardDef N n ω) j μ : ℝ) = 0 := by
    intro j hj
    have ht : nnrealSumDef_14 U (zmodNnrealCardDef N n ω) j μ = 0 := by
      simp [nnrealSumDef_14, zmodNnrealCardDef, not_lt.2 hj]
    refine ⟨?_, ?_, by rw [ht]; rfl⟩
    · refine Finset.sum_eq_zero fun v _ => ?_
      rw [(H.ha v).2.2.2 j hj, (H.hc v).2.2.2 j hj]
      simp
    · rw [← h_step_55153 j, ht]
      simp
  exact aux_le_lem_10508 n (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) (fun j => (zmodNnrealFinsetDef_13 N (a - c) j μ : ℝ)) (fun j => (nnrealSumDef_14 U (zmodNnrealCardDef N n ω) j μ : ℝ)) h_step_55153 (fun j => NNReal.coe_nonneg _) h_step_51854
    (sum_le_of_zmod_nnreal_lem_12 N (fun v j => H.hac v j μ hμ)) hz j


theorem nnreal_finset_le_lem_2 (H : ZmodNnrealCardStruct N n a c U ω) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) (j : ℕ) :
    ((N.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U (zmodNnrealCardDef N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), nnrealSumDef_14 U (zmodNnrealCardDef N n ω) m μ) ≤ zmodNnrealFinsetDef_26 N a c j μ ∧
      ((zmodNnrealFinsetDef_18 N n a c U (zmodNnrealCardDef N n ω)) j μ : ℝ) = finsetSumDef_5 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (zmodNnrealFinsetDef_13 N (a - c) j μ : ℝ)) (fun j => (nnrealSumDef_14 U (zmodNnrealCardDef N n ω) j μ : ℝ)) j := by
  have hr := (card_sum_le_lem_74 H hμ j).2
  unfold finsetSumDef_5 at hr
  have hle : ((N.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U (zmodNnrealCardDef N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), nnrealSumDef_14 U (zmodNnrealCardDef N n ω) m μ) ≤ zmodNnrealFinsetDef_26 N a c j μ := by
    rw [← NNReal.coe_le_coe, sum_eq_lem_407 H j hμ]
    push_cast
    linarith
  refine ⟨hle, ?_⟩
  unfold zmodNnrealFinsetDef_18 finsetSumDef_5
  rw [NNReal.coe_sub hle, sum_eq_lem_407 H j hμ]
  push_cast
  ring

theorem nnreal_card_lem (H : ZmodNnrealCardStruct N n a c U ω) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) (j : ℕ) :
    nnrealFinsetSumDef n U (zmodNnrealCardDef N n ω) (zmodNnrealFinsetDef_18 N n a c U (zmodNnrealCardDef N n ω)) j μ + (N.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U (zmodNnrealCardDef N n ω) j μ =
      zmodNnrealFinsetDef_26 N a c j μ := by
  have hle := (nnreal_finset_le_lem_2 H hμ j).1
  unfold nnrealFinsetSumDef zmodNnrealFinsetDef_18
  rw [add_assoc, add_comm (∑ m ∈ (Finset.range n).filter (j < ·), nnrealSumDef_14 U (zmodNnrealCardDef N n ω) m μ),
    tsub_add_cancel_of_le hle]

theorem aux_eq_zero_lem_883 (H : ZmodNnrealCardStruct N n a c U ω) {j : ℕ} (hj : n ≤ j) : zmodNnrealFinsetDef_26 N a c j = 0 := by
  funext μ
  have ha0 : ∀ v, a v j = 0 := fun v => (H.ha v).2.2.2 j hj
  have hc0 : ∀ v, c v j = 0 := fun v => (H.hc v).2.2.2 j hj
  simp [zmodNnrealFinsetDef_26, aux_sym_9833.aux_sym_23, Set.indicator_apply, ha0, hc0]

theorem measurable_lem_161 (H : ZmodNnrealCardStruct N n a c U ω) (j : ℕ) : Measurable (zmodNnrealFinsetDef_26 N a c j) := by
  have h_step_52638 : ∀ v, Measurable (a v j) := fun v => (H.ha v).1 j
  have h_step_34844 : ∀ v, Measurable (c v j) := fun v => (H.hc v).1 j
  have h_step_23288 : ∀ v, Measurable fun μ => (((a - c) v j μ : ℝ≥0) : ℝ) :=
    fun v => ((h_step_52638 v).sub (h_step_34844 v)).coe_nnreal_real
  have hg : Measurable (zmodNnrealFinsetDef_13 N (a - c) j) := by
    unfold zmodNnrealFinsetDef_13
    refine Measurable.real_toNNReal (Measurable.sub (Finset.measurable_sum _ fun v _ => ?_)
      (measurable_const.mul measurable_id))
    exact (measurable_const.mul ((h_step_23288 v).min measurable_id)).sub (h_step_23288 v)
  unfold zmodNnrealFinsetDef_26 aux_sym_9833.aux_sym_23
  refine Measurable.indicator ?_ (measurable_lem_43 H.hW)
  exact ((Finset.measurable_sum _ fun v _ => (h_step_52638 v).add (h_step_34844 v)).sub hg).div_const _

theorem measurable_of_nnreal_lem_12 {U : ι → Set ℝ} (h_step_14736 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (nnrealSumDef_14 U γ m) := by
  unfold nnrealSumDef_14
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_real_toNNReal.indicator (h_step_14736 i))

theorem of_measurable_lem_35 (H : ZmodNnrealCardStruct N n a c U ω) (h_step_14736 : ∀ i, MeasurableSet (U i)) :
    AuxNs5949 n (zmodNnrealFinsetDef_18 N n a c U (zmodNnrealCardDef N n ω)) := by
  classical
  choose aux_sym_7615 h_step_37978 using fun v => (H.ha v).2.1
  choose aux_sym_7990 hBc using fun v => (H.hc v).2.1
  refine ⟨fun j => ?_, ⟨∑ v ∈ N, (aux_sym_7615 v + aux_sym_7990 v), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold zmodNnrealFinsetDef_18
    exact (measurable_lem_161 H j).sub ((measurable_const.mul (measurable_of_nnreal_lem_12 h_step_14736 _ j)).add
      (Finset.measurable_sum _ fun m _ => measurable_of_nnreal_lem_12 h_step_14736 _ m))
  · unfold zmodNnrealFinsetDef_18 zmodNnrealFinsetDef_26 aux_sym_9833.aux_sym_23
    refine tsub_le_self.trans ?_
    rw [Set.indicator_apply]
    split_ifs
    · refine (NNReal.half_le_self _).trans (tsub_le_self.trans (Finset.sum_le_sum fun v _ => ?_))
      exact add_le_add (h_step_37978 v j μ) (hBc v j μ)
    · exact bot_le
  · by_cases hμ : μ ∈ aux_decl_165 p
    · rw [← NNReal.coe_le_coe, (nnreal_finset_le_lem_2 H hμ (j + 1)).2, (nnreal_finset_le_lem_2 H hμ j).2]
      exact (card_sum_le_lem_74 H hμ j).1
    · have : zmodNnrealFinsetDef_26 N a c (j + 1) μ = 0 := by
        simp [zmodNnrealFinsetDef_26, aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
      simp [zmodNnrealFinsetDef_18, this]
  · funext μ
    simp [zmodNnrealFinsetDef_18, aux_eq_zero_lem_883 H hj]

end aux_sym_9833.Cone.AuxNs6175
