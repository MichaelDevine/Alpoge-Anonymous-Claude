import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_31579 : auxDef_13653 := by
  rintro hT k V V' _ _ _ _ _ b ν ν' _ _ ⟨r, e, rfl, h⟩ ⟨r', e', rfl, h'⟩
  obtain ⟨on, sp⟩ := hT k V V' b ν ν' r r' e e' h h'
  refine ⟨⟨_, _, sp, on⟩, fun s hs h1 => ?_, fun v aux_sym_6589 v' hv' => ?_⟩
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sp.ge hs)
    refine sum_mem fun p _ => ?_
    rw [smul_tmul']
    exact aux_mem_lem_279 ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩),
      (aux_lem_4613 h _ _).trans_le ((aux_lem_31098 on a p).trans h1)⟩ ⟨Submodule.subset_span ⟨_, rfl⟩, (aux_eq_lem_14122 h' _).le⟩
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 aux_sym_6589
    obtain ⟨x', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv'
    have := on fun p => x (finProdFinEquiv.symm p).1 * x' (finProdFinEquiv.symm p).2
    rw [finProdFinEquiv.symm.sum_comp fun p : Fin r × Fin r' => (x p.1 * x' p.2) • e p.1 ⊗ₜ[k] e' p.2,
      Fintype.sum_prod_type] at this
    simp only [← smul_tmul_smul, ← tmul_sum, ← sum_tmul] at this
    rw [this]
    exact Finset.sup_le fun p _ => by rw [map_mul]; exact mul_le_mul' (aux_lem_31098 h x _) (aux_lem_31098 h' x' _)

end aux_sym_5167.AuxNs6291.AuxNs417
