import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.CombinatoricsGraph.WLe222

set_option autoImplicit false
namespace UniformPoints2.CombinatoricsGraphNs880.W

theorem core_arithmetic_eq_lem_24382 : UniformPoints2.W.IsProdLePred8 := by
  unfold UniformPoints2.W.IsProdLePred8 UniformBounds.MatrixLinearStruct36
  intro k K _ _ _ _ ι κ _ _ z x c c'
  exact ⟨combinatorics_graph_prop_lem_1652 z x, fun h => ⟨combinatorics_graph_prop_lem_1244 h, combinatorics_graph_prop_lem_1434 h, fun μ _ w hw => combinatorics_graph_prop_lem_1528 h hw⟩, prod_mem_of_card_lem_2, fun a b ha hb => combinatorics_graph_prop_lem_266 ha hb⟩

end UniformPoints2.CombinatoricsGraphNs880.W
