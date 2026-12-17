import Proofs.Metric.ZmodPrimeDist9

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

theorem aux_lem_30806 : primeFinsetDef_18 := by
  intro p _ _ W _ σ Γ _ _ Z x s i aux_sym_5944 hx hi
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 aux_sym_5944 hx
  rw [← eq_of_finset_lem_289 h_step_11735 (s.notMem_erase i) fun j _ => hmem j, Finset.insert_erase hi]

end aux_sym_5167.E.AuxNs6906
