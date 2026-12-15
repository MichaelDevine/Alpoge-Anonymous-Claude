import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem
import Proofs.MatrixLinear.PolynomialRingsNs106SumExists320

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem matrix_linear_eq_lem_1470 : IsArtinGaloisEqPred156 := by
  intro k V V' _ _ _ _ _ U'
  refine ⟨fun I U s hs h => ?_, fun U => ?_⟩
  · obtain ⟨r, u, q, -, hq, -, witt_subspace_eq_lem_336, rfl⟩ := sum_exists_lem_320 k V V' ⊤ U' s hs
    obtain ⟨g, -, hg⟩ := sum_eq_of_lin_indep_lem_8 hq
    refine Submodule.sum_mem _ fun l _ => matrix_linear_mem_of_submodule_lem_96 ((Submodule.mem_iInf _).2 fun p => ?_) (witt_subspace_eq_lem_336 l)
    have := matrix_linear_prop_of_submodule_lem_96 (p := fun s => TensorProduct.rid k V ((g l).lTensor V s) ∈ U p)
      (fun u hu q _ => by simpa using (U p).smul_mem _ hu) (fun s t h1 h2 => by simpa using add_mem h1 h2) (h p)
    simpa [hg] using this
  · have e := LinearEquiv.ofInjective (TensorProduct.mapIncl U U')
      (Module.Flat.tensorProduct_mapIncl_injective_of_right U U')
    rw [show LinearMap.range (TensorProduct.mapIncl U U') = box U U' from TensorProduct.range_mapIncl U U'] at e
    exact ⟨by rw [← e.finrank_eq, finrank_tensorProduct], fun _ _ => Module.Finite.equiv e⟩

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
