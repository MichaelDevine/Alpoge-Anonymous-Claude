module
public import Proofs.Measure.MeasurableMeasureIntegrable175

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs2527.AuxStruct27
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {J : Type}

theorem nnreal_le_lem_18 (h_step_41930 : MeasurableSet (aux_decl_165 p)) {x : ℕ → ℝ → ℝ≥0} (hx : AuxNs5949 n x) (j : ℕ) :
    Measurable (aux_sym_9833.aux_sym_23 p (x j)) ∧ ∃ B : ℝ≥0, ∀ μ, aux_sym_9833.aux_sym_23 p (x j) μ ≤ B := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hx
  refine ⟨(hm j).indicator h_step_41930, B, fun μ => ?_⟩
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    exact hB j μ
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
    exact zero_le

variable {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

end aux_sym_9833.Cone.AuxNs2527.AuxStruct27
