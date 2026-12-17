import Proofs.Scheme.SchemeMvpolyAevalIff
import Proofs.Scheme.SchemeLocalRingAlgHomSubset

namespace AuxNs4536

theorem aux_sym_7210 : AuxNs4989 := fun _ _ _ c =>
  ⟨fun q m hq => AuxNs4989.aeval_iff_of_mvpoly_lem_24 c q m hq, fun _ _ hY aux_sym_5944 h => AuxNs4989.subset_of_alg_hom_lem_2 hY aux_sym_5944 h⟩

end AuxNs4536
