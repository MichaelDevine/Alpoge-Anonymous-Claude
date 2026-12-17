import Proofs.General.AuxLemmas691
import Proofs.General.AuxLemmas827
import Proofs.General.AuxLemmas948
import Proofs.General.AuxLemmas964
import Proofs.General.AuxLemmas956
import Proofs.Measure.MeasureIntegralNumberFieldEq2
import Proofs.NumberField.NumberFieldPlaceLaurent6
import Proofs.General.AuxLemmas886
import Proofs.General.AuxDefs35
import Proofs.Scheme.SchemeNumberFieldPlace2

namespace aux_sym_5167.AuxNs2369
open aux_sym_7962

def AuxNs1028 : Prop := ∀ s : ℕ,
  (∀ n ≤ s, numberFieldPolyFinrankDef_21 n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound_2 24 s)) ∧ ∀ g, 0 < g →
    (g ≤ s → numberFieldFinrankDef_30 g s (1 / (s + 1)) (nestedBound_2 22 s) ∧
      numberFieldLaurentFinrankDef_4 g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound_2 22 s + 4 * s)) ∧ ∀ n, g + n ≤ s →
    numberFieldFinrankDef_27 g n s (1 / (s + 1)) (nestedBound_2 23 s) ∧ numberFieldFinrankAlgHomDef_2 g n s (1 / (s + 1)) (nestedBound_2 23 s + 4 * s)

def AuxNs5977 : Prop := ∀ s g : ℕ, 0 < g →
  (g ≤ s → numberFieldFinrankCardDef_4 g 0 s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound_2 22 s + 4 * s)) ∧
    ∀ n, g + n ≤ s → numberFieldFinrankCardDef_4 g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (nestedBound_2 23 s + 4 * s)

def auxDef_4402 : Prop := ∀ c < (1 : ℝ), ∀ c' B,
  (∀ n : ℕ, 0 < n → ¬ numberFieldFinrankCardDef_4 (2 * n + 1 - n.gcd 4) 0 1 c c' B) ∧
    ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ¬ numberFieldFinrankCardDef_4 g 0 r c' c B

theorem aux_eq_lem_543 : auxDef_11712 = nestedBound_2 24 := by
  rw [auxDef_11712, nestedBound_2]

theorem aux_lem_32311 (T : aux_sym_8946) (U : AuxStruct211) : AuxNs1028 := fun s =>
  ⟨fun n le => aux_lem_20553 T U aux_sym_279.aux_lem_16388 (by positivity)
      (aux_eq_lem_543 ▸ (aux_lem_16737.2 s n le).2.1),
    fun g pos => ⟨fun le => ⟨aux_lem_10672 T U pos (pointHeightDiagonal.2 s g pos le),
        aux_lem_6911 T U pos ((AuxNs1254.aux_iff_lem_635 _ _ _ _).1 (aux_decl_726 s g pos le))⟩,
      fun n le => ⟨aux_lem_10086 T U pos (pairHeightDiagonal.2 s g n pos le).2,
        aux_lem_16563 T U pos (aux_lem_16147 s g n pos le)⟩⟩⟩

theorem aux_lem_22715 (T : aux_sym_8946) (U : AuxStruct211) : auxDef_11699 ∧ aux_sym_6479 :=
  ⟨aux_lem_1202 T U aux_sym_279.aux_lem_16388 aux_sym_7962.aux_sym_8652.1 aux_sym_7962.aux_sym_8652.2.1,
    aux_lem_13400 T Field.AuxNs1082.aux_decl_16 AuxNs1254.aux_lem_26032⟩

theorem aux_lem_7047 (T : aux_sym_8946) (U : AuxStruct211) (V : AuxStruct197) : AuxNs5977 ∧ auxDef_4402 :=
  ⟨fun s g pos => ⟨fun le => (V.fld_2923 _ _ _ _ _).1.2 (((aux_lem_32311 T U s).2 g pos).1 le).2,
      fun n le => ((V.fld_2923 _ _ _ 0 _).2 n).2 (((aux_lem_32311 T U s).2 g pos).2 n le).2⟩,
    fun c hc c' B => ⟨fun n pos h => (aux_lem_22715 T U).2.1 n pos c hc c' B ((V.fld_2923 _ _ _ _ _).1.1 h),
      fun g r hg hr h => (aux_lem_22715 T U).2.2 g r hg hr c hc c' B ((V.fld_2923 _ _ _ _ _).1.1 h)⟩⟩

theorem aux_lem_27454 (T : aux_sym_8946) (U : AuxStruct211) : AuxNs5070 ∧ numberFieldDef_12 :=
  ⟨aux_lem_5493 T Field.AuxNs1082.aux_decl_16 aux_sym_1929 aux_sym_7962.aux_sym_7348,
    aux_lem_11365 T U Field.AuxNs1082.aux_decl_16 aux_lem_21802 aux_sym_7962.aux_sym_7348⟩

end aux_sym_5167.AuxNs2369
