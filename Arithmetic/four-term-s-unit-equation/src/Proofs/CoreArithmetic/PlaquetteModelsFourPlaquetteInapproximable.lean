module

public import Proofs.CoreArithmetic.PlaquetteModelsContradictionPlaquetteAnd
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogCardLe

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels

theorem four_plaquette_inapproximable : FourPlaquetteInapproximable :=
  Classical.byContradiction fun h => contradiction_of_plaquette_and_expander_routing (ExpanderPlaquetteDuality.core_arithmetic_eq_lem_2712 h) (ExpanderPlaquetteDuality.core_arithmetic_eq_lem_19836 h)

end PlacedTensorLiouville.PlaquetteModels
