module
public import Proofs.Measure.MeasureIntegrableIntegralDefs14
public import Proofs.Measure.MeasureMatrixRingHom5
public import Proofs.Measure.MeasureLinIndepZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.MeasureZmodNs95
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_2444

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W)

theorem zmod_sum_ne_zero_lem {e f : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e f)) :
    ∃ B : AuxNs857 p W.M, B.m = D.m ∧ ∀ γ (d : auxDef_270 p), aux_sym_5666 p γ → d ≠ 0 → aux_sym_5910 p 2 d →
      B.F γ d = D.aux_sym_2265 γ fun ω => ∑ α : Fin 2, d α * (![e, f] : Fin 2 → aux_sym_1797 → ZMod p) α ω := by
  have hE : AuxNs2909 fun ω α => (![e, f] : Fin 2 → aux_sym_1797 → ZMod p) α ω := aux_lem_21941.2 he
  obtain ⟨aux_sym_8534, h_step_23733⟩ := AuxNs2909.aux_exists_lem_448 hE
  obtain ⟨B, hm, hF, -⟩ := D.zmod_finsupp_ne_zero_lem hE h_step_23733
  exact ⟨B, hm, hF⟩

end aux_sym_9833.Cone.MeasureZmodNs95
