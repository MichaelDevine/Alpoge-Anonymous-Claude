import Proofs.General.AuxLemmas761
import Proofs.General.AuxLemmas930
import Proofs.General.AuxLemmas680
import Proofs.General.AuxLemmas699
import Proofs.General.AuxDefs38

namespace aux_sym_5167.AuxNs2369
open aux_sym_7962

theorem aux_lem_20643 : AuxStruct130 :=
  have s := Field.aux_sym_7389
  have c := AuxNs3968.AuxNs204.aux_decl_89
  have p := s.aux_sym_2113 s.closure
  ⟨aux_sym_5141, c, p, s.aux_sym_4383 s.closure p, s.aux_sym_7455 c s.closure p (s.aux_sym_4383 s.closure p),
    s.dimension s.closure s.regular,
    s.expansion c s.closure p s.regular aux_sym_5141.aux_sym_1139 (s.parameter s.closure s.regular aux_sym_5141.aux_sym_1139),
    Field.AuxNs1082.aux_sym_7389.top c s.closure p⟩

end aux_sym_5167.AuxNs2369
