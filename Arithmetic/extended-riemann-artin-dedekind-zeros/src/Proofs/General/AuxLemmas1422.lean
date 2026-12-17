module
public import Proofs.Finset.LogFinsetCardDefs3
import Proofs.General.AuxLeLemmas162
import Proofs.General.CardLe17
import Proofs.General.LogCardLe8
import Proofs.General.Card31

@[expose] public section

namespace aux_sym_4249.AuxNs385

private theorem Choice.aux_sym_187 {k : aux_sym_584} {aux_sym_9236 : AuxStruct72} {P : aux_sym_25} {g : AuxStruct282} (h : Choice k aux_sym_9236 P g) : aux_sym_5591 k aux_sym_9236 P := by
  exact ⟨
    h.aux_sym_9003, h.aux_sym_6212, h.aux_sym_2337, h.aux_sym_4882, h.aux_sym_2799, h.aux_sym_10425, h.aux_sym_6012, h.aux_sym_7354,
    h.aux_sym_8881, h.aux_sym_4072, h.aux_sym_10748, h.aux_sym_9421, h.aux_sym_10586, h.aux_sym_5087, h.aux_sym_1593, h.aux_sym_10900,
    h.aux_sym_10851, h.aux_sym_8749, h.aux_sym_1550, h.aux_sym_9321, h.aux_sym_8369, h.aux_sym_2778, h.aux_sym_1531, h.AuxNs280,
    h.aux_le_lem_119, h.aux_decl_241, h.aux_decl_269, h.aux_sym_1247, h.aux_sym_2187, h.aux_sym_3490, h.aux_sym_10256, h.aux_sym_6523,
    h.aux_sym_2344, h.aux_sym_8380, h.aux_sym_8407, h.aux_sym_6691, h.aux_sym_5404, h.aux_sym_9087, h.aux_sym_7089, h.aux_sym_7635,
    h.aux_sym_4725, h.aux_sym_5959, h.aux_sym_6145, h.aux_sym_8537, h.aux_sym_9517, h.aux_sym_8646, h.aux_sym_8364, h.aux_sym_3762,
    h.aux_sym_9909, h.aux_sym_2429, h.aux_sym_8488, h.aux_sym_5669, h.aux_sym_4275, h.aux_sym_908, h.aux_sym_10143, h.aux_sym_2175,
    h.aux_sym_679, h.aux_sym_8011, h.aux_sym_8674, h.aux_sym_9829, h.aux_sym_3625, h.aux_sym_4710, h.aux_sym_7571, h.aux_sym_1151,
    h.aux_sym_10367, h.aux_sym_6715, h.aux_decl_247, h.aux_decl_328, h.aux_lem_570, h.aux_sym_5663, h.aux_sym_6133, h.aux_lem_429,
    h.aux_sym_9368, h.aux_sym_9616, h.aux_sym_647, h.aux_sym_3929, h.aux_sym_3541, h.aux_sym_3114, h.aux_sym_8301, h.aux_sym_651,
    h.aux_sym_6903, h.aux_sym_1278, h.aux_sym_6117, h.aux_sym_6508, h.aux_sym_3861, h.aux_sym_3822, h.aux_sym_6916, h.aux_sym_7251,
    h.aux_sym_5706, h.aux_sym_9650, h.aux_sym_2494, h.aux_sym_4752, h.aux_sym_7809, h.aux_sym_5396, h.aux_sym_4412, h.aux_sym_1153,
    h.aux_sym_3457, h.aux_sym_1140, h.aux_sym_10319, h.aux_lem_16994⟩

set_option linter.unusedVariables false in
theorem aux_le_lem_3124 (k : aux_sym_584) (h1 : 1 ≤ k.a) (h2 : 1 ≤ k.e) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ aux_sym_9236 : AuxStruct72, aux_sym_9236.e' = e' →
    0 < aux_sym_9236.K → ∃ P, aux_sym_5591 k aux_sym_9236 P := by
  obtain ⟨e', aux_sym_7719, hc⟩ := aux_lem_6996 k h1 h3
  refine ⟨e', aux_sym_7719, fun aux_sym_9236 h_step_54209 _ => ?_⟩
  obtain ⟨P, g, hP⟩ := hc aux_sym_9236 h_step_54209
  exact ⟨P, hP.aux_sym_187⟩

end aux_sym_4249.AuxNs385
