import Proofs.General.AuxLemmas776
import Proofs.General.AuxLemmas687
import Proofs.Measure.MeasurableMeasureIntegral49

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

theorem aux_sym_5141 : AuxStruct306 :=
  have s := Field.aux_sym_7389
  have p := s.aux_sym_2113 s.closure
  ⟨s.closure, p, s.aux_sym_4383 s.closure p, s.aux_sym_7455 AuxNs3968.AuxNs204.aux_decl_89 s.closure p (s.aux_sym_4383 s.closure p),
    Field.aux_sym_8699, Field.AuxNs1082.aux_sym_2536⟩

theorem aux_sym_9519 : Field.AuxNs1082.AuxNs215 ∧ Field.AuxNs1082.laurentFinrankSubmoduleDef :=
  ⟨Field.AuxNs1082.aux_sym_7389.slope Field.aux_sym_7389.closure, Field.AuxNs1082.aux_sym_7389.aux_sym_4498 AuxNs3968.AuxNs204.aux_decl_89⟩

theorem aux_exists_lem_176 (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    ∃ B, numberFieldPlaceLaurentDef_3 g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) B :=
  ⟨_, (aux_iff_lem_635 _ _ _ _).1 (aux_decl_726 s g pos le)⟩

end aux_sym_5167.aux_sym_7962.AuxNs1254
