import Proofs.NumberField.NumberFieldPlacePolyLe7
import Proofs.General.AuxLemmas696
import Proofs.General.AuxLemmas726
import Proofs.General.AuxLemmas680
import Proofs.General.AuxLemmas668
import Proofs.General.AuxLemmas824
import Proofs.General.AuxLemmas875
import Proofs.Scheme.SchemeNumberFieldPlace2
import Proofs.General.AuxLemmas712

namespace aux_sym_5167.AuxNs2369
open aux_sym_7962

def auxDef_9872 : Prop := ∀ s : ℕ,
  (∀ n ≤ s, numberFieldPolyFinrankDef_21 n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ∧ ∀ g, 0 < g →
    (g ≤ s → numberFieldFinrankDef_30 g s (1 / (s + 1)) (ack 19 (s + 5)) ∧
      numberFieldLaurentFinrankDef_4 g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧ ∀ n, g + n ≤ s →
    numberFieldFinrankDef_27 g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧ numberFieldFinrankAlgHomDef_2 g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def auxDef_2100 : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  numberFieldFinrankCardDef_4 g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def auxDef_6722 : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → finrankDef_22 0 n s (1 / (s + 1)) (ack 16 (s + 5) + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → finrankDef_22 g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

theorem aux_lem_24444 (line : AuxNs237) (point : AuxNs3968.auxDef_12809) (pair : auxDef_1319) :
    auxDef_9872 := fun s =>
  ⟨fun n le => aux_lem_20553 aux_sym_1114 aux_lem_17466 aux_sym_279.aux_lem_16388 (by positivity) (line s n le).2.1,
    fun g pos => ⟨fun le => ⟨aux_lem_10672 aux_sym_1114 aux_lem_17466 pos (point s g pos le),
        aux_lem_6911 aux_sym_1114 aux_lem_17466 pos ((AuxNs1254.aux_iff_lem_635 _ _ _ _).1
          (AuxNs5246.aux_sym_7389.top AuxNs3968.AuxNs204.aux_decl_89 g s _ _ pos (point s g pos le)))⟩,
      fun n le => ⟨aux_lem_10086 aux_sym_1114 aux_lem_17466 pos (pair s g n pos le).2,
        aux_lem_16563 aux_sym_1114 aux_lem_17466 pos (AuxNs3697.AuxNs157.aux_lem_220.1 g n s _ _ pos (pair s g n pos le).1)⟩⟩⟩

theorem aux_lem_22832 : auxDef_9872 := aux_lem_24444 aux_sym_7962.aux_lem_106 aux_lem_17994 aux_lem_7685

theorem aux_lem_9980 : auxDef_2100 := fun s g n pos le =>
  ((aux_lem_21465.fld_2923 _ _ _ 0 _).2 n).2 (((aux_lem_22832 s).2 g pos).2 n le).2

theorem aux_lem_7505 : auxDef_6722 := fun s n =>
  ⟨fun two le => (aux_lem_29664 n two).1 s _ _ ((aux_lem_22832 s).1 n le),
    fun g pos le => aux_sym_2039 g n s _ _ pos (((aux_lem_22832 s).2 g pos).2 n le).1⟩

end aux_sym_5167.AuxNs2369
