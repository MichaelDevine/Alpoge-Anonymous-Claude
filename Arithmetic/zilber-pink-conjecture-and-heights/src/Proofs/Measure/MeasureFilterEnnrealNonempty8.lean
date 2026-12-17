module

public import Proofs.Measure.MeasureIntegrableIntegralExists
public import Proofs.Measure.MeasureMatrixPrimeLe4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

theorem AuxNs5145.aux_nonempty_lem_100 (P : AuxNs5145) : Nonempty aux_sym_142 := by
  obtain ⟨W, hW, aux_sym_4773⟩ := prime_filter_le_lem
  have h := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.aux_exists_lem_418 W (hyperfilter ℕ)
  obtain ⟨M, F, r, gen⟩ := (hl.aux_lem_7770 h hW).aux_lem_93 aux_sym_10855
  obtain ⟨h_step_9913, h_step_46715⟩ := aux_sym_4773 P _ J Δ h hl
  exact ⟨⟨⟨J, Δ, M, F, hl.aux_lem_7770 h hW, r, gen, hl.aux_decl_100 h hW r, hl.add h hW r, hl.lift h hW r,
    hl.aux_sym_5311 h hW r⟩, hl.aux_lem_415 h hW r, h_step_9913, h_step_46715⟩⟩
end aux_sym_4249
