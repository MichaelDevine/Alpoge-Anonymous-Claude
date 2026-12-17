module
public import Proofs.Measure.MeasureIntegralGalois16
public import Proofs.Measure.MeasurableMeasureExpMem2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace aux_sym_10159

theorem aux_sym_5182 (g : aux_sym_6503) (iA : ℕ) (Q : ℝ) (m : ℕ) (μ : ℝ) :
    nnrealDef_131 g iA Q m μ = 0 ∨ nnrealDef_131 g iA Q m μ = 1 := by
  unfold nnrealDef_131 aux_sym_6503.nnrealFinsetIndicatorDef_9
  split_ifs with hm
  · by_cases h : iA + 1 ≤ logDef_10 g iA Q
    · have key := aux_sym_9833.AuxNs4418.exp_finset_mem_lem_2 g h μ
      have hc : ((∑ i ∈ Finset.Ico (iA + 1) (logDef_10 g iA Q), (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((logDef_10 g iA Q : ℝ) * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
        rw [NNReal.coe_sum, ← key]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : μ ∈ g.aux_sym_2084 i <;> simp [Set.indicator, hi]
      rcases Set.indicator_eq_zero_or_self (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((logDef_10 g iA Q : ℝ) * g.η))) (fun _ => (1 : ℝ)) μ with h0 | h1
      · exact Or.inl (NNReal.coe_eq_zero.mp (hc.trans h0))
      · exact Or.inr (NNReal.coe_eq_one.mp (hc.trans h1))
    · left
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · exact Or.inl rfl

end aux_sym_10159

end aux_sym_9833.Field.AuxNs305.AuxNs6869
