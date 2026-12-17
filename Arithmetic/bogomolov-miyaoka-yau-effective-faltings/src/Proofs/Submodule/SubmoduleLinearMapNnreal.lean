import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem
import Proofs.LinearMap.LinIndepLinearMapNnreal

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_3519 : auxDef_1257 := by
  intro k V V' _ _ _ _ _ U'
  refine ⟨fun I U s hs h => ?_, fun U => ?_⟩
  · obtain ⟨r, u, q, -, hq, -, aux_sym_1323, rfl⟩ := aux_lem_30239 k V V' ⊤ U' s hs
    obtain ⟨g, -, hg⟩ := linear_map_sum_eq_of_lin_indep_lem hq
    refine Submodule.sum_mem _ fun l _ => mem_of_submodule_lem_48 ((Submodule.mem_iInf _).2 fun p => ?_) (aux_sym_1323 l)
    have := of_submodule_lem_39 (p := fun s => TensorProduct.rid k V ((g l).lTensor V s) ∈ U p)
      (fun u hu q _ => by simpa using (U p).smul_mem _ hu) (fun s t h1 h2 => by simpa using add_mem h1 h2) (h p)
    simpa [hg] using this
  · have e := LinearEquiv.ofInjective (TensorProduct.mapIncl U U')
      (Module.Flat.tensorProduct_mapIncl_injective_of_right U U')
    rw [show LinearMap.range (TensorProduct.mapIncl U U') = box U U' from TensorProduct.range_mapIncl U U'] at e
    exact ⟨by rw [← e.finrank_eq, finrank_tensorProduct], fun _ _ => Module.Finite.equiv e⟩

end aux_sym_5167.AuxNs6291.AuxNs417
