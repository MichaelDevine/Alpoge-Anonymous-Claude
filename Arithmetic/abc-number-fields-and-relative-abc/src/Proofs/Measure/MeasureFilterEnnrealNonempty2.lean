module

public import Proofs.Measure.MeasureIntegrableIntegralEq7
public import Proofs.Measure.MeasureMatrixPrimeLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

theorem AuxNs5145.aux_nonempty_lem_100 (P : AuxNs5145) : Nonempty aux_sym_142 := by
  obtain ⟨W, hW, pow⟩ := prime_filter_le_lem
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.aux_exists_lem_418 W (hyperfilter ℕ)
  have h := hl.aux_lem_7770 h𝒰 hW
  obtain ⟨M, F, r, gen⟩ := h.aux_lem_93 aux_sym_10855
  exact ⟨⟨⟨J, Δ, M, F, h, r, gen, hl.aux_decl_100 h𝒰 hW r, hl.add h𝒰 hW r, hl.lift h𝒰 hW r, hl.aux_sym_5311 h𝒰 hW r⟩,
    hl.aux_lem_415 h𝒰 hW r, (pow P _ J Δ h𝒰 hl).1, (pow P _ J Δ h𝒰 hl).2⟩⟩

end aux_sym_4249
