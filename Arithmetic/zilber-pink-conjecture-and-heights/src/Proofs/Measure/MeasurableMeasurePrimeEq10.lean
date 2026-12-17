module
public import Proofs.Measure.MeasurableMeasureIntegrable153
public import Proofs.Measure.MeasurableMeasureZmodLe29

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs2527
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem finset_sum_eq_of_nnreal_lem_7 (hW : auxDef_5356) (hA : AuxNs5949 n A) (hC : AuxNs5949 n C)
    (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : measurableIUnionDef_2 p δ' f U) {b : ℕ → ℝ → ℝ≥0} (hb : AuxNs5949 n b) :
    aux_decl_156 p n b C = aux_decl_156 p n b (nnrealFinsetSumDef_3 n U A C) +
      ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (auxDef_11240 n U A C q.1 q.2 : ℝ) * aux_decl_156 p n b (auxDef_5939 q.1 (aux_sym_9676 (U q.2))) := by
  have h_step_41930 : MeasurableSet (aux_decl_165 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨hpos, hUI, -⟩ := aux_eq_zero_lem_168 (A := A) (C := C) (n := n) hU
  have hφ := of_measurable_i_union_lem hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  unfold aux_decl_156
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hH, h_step_53716⟩ := AuxStruct27.nnreal_le_lem_18 h_step_41930 hb j
  obtain ⟨hP, hPb⟩ := AuxStruct27.nnreal_le_lem_18 h_step_41930 hφ j
  have e := AuxStruct27.sum_eq_of_measurable_nnreal_lem (p := p) (Finset.range n ×ˢ Finset.univ)
    (fun q => auxDef_11240 n U A C q.1 q.2) hH h_step_53716 hP hPb
    (g := fun q => aux_sym_9833.aux_sym_23 p (auxDef_5939 q.1 (aux_sym_9676 (U q.2)) j))
    (fun q _ => (AuxStruct27.nnreal_le_lem_18 h_step_41930 (of_measurable_lem_19 (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).1)
    (fun q _ => (AuxStruct27.nnreal_le_lem_18 h_step_41930 (of_measurable_lem_19 (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).2)
  trans integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (b j)) (aux_sym_9833.aux_sym_23 p (nnrealFinsetSumDef_3 n U A C j) +
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, auxDef_11240 n U A C q.1 q.2 • aux_sym_9833.aux_sym_23 p (auxDef_5939 q.1 (aux_sym_9676 (U q.2)) j))
  · congr 1
    funext μ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux_sym_9833.aux_sym_23]
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [Set.indicator_of_mem hμ]
      rw [← eq_of_i_union_lem hU.2.1 hpos hU.2.2.1 hAC j μ]
      unfold nnrealFinsetSumDef nnrealSumDef_14
      rw [Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [auxDef_5939]
      split_ifs <;> simp
    · simp [Set.indicator_of_notMem hμ]
  · rw [e]

end aux_sym_9833.Cone.AuxNs2527
