import Proofs.General.AuxLemmas1099
import Proofs.General.AuxLemmas1146
import Proofs.General.AuxLemmas1098
import Proofs.General.AuxLemmas1149

namespace aux_sym_5167.AuxNs2305.AuxNs1442

open AuxNs3019 NumberFieldFinrankNs2 NumberFieldNs2

def auxDef_893 (_ : Unit) :=
  (auxDef_357, auxDef_11543, auxDef_10742,
    auxDef_7705, auxDef_4914, auxDef_3665,
    auxDef_12858, auxDef_13226, szpiroFieldSharpConst_2,
    auxDef_5952, auxDef_11739, auxDef_8322)

def auxDef_13245 (_ : Unit) :=
  (AuxNs482.auxDef_12443, AuxNs482.auxDef_1773, AuxNs482.auxDef_9542,
    AuxNs482.auxDef_9824, AuxNs482.auxDef_10738, AuxNs482.auxDef_1383,
    AuxNs482.finsetSumDef_68, AuxNs482.auxDef_4862, AuxNs482.auxDef_3352,
    AuxNs482.auxDef_14053, finsetSumDef_116, auxDef_2342)

def auxDef_8235 (_ : Unit) :=
  (auxDef_12674, auxDef_6281, auxDef_10776,
    finsetSumDef_8, auxDef_13089, auxDef_13892,
    auxDef_7795, auxDef_12786, auxDef_7222,
    AuxNs1893.auxDef_8733, AuxNs1893.aux_sym_10775, AuxNs1893.auxDef_10037)

def auxDef_4834 (_ : Unit) :=
  (AuxNs5030.auxDef_13405, AuxNs5030.auxDef_2377, AuxNs5030.auxDef_7861,
    AuxNs5030.auxDef_13088, auxDef_3238, auxDef_978,
    auxDef_13051, finsetSumDef_25, auxDef_10348,
    auxDef_729, auxDef_7969, auxDef_5979)

def auxDef_2281 (_ : Unit) :=
  (auxDef_8342, aux_sym_4370, logDef_30,
    logDef_38, aux_sym_5296, aux_sym_2973,
    auxDef_3981, auxDef_8266, auxDef_3712,
    auxDef_7240, AuxNs1607.AuxNs3439.auxDef_7437, AuxNs6292.logDef_50)

def auxDef_467 (_ : Unit) :=
  (AuxNs6292.logDef_35)

theorem computable_lem_39 :
    Computable fun p : ℕ × ℕ × ℕ => auxDef_11287 p.1 p.2.1 p.2.2 :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp
    (Primrec.nat_add.comp (Primrec.fst.comp .snd) (.const 2)).to_comp
    (AuxNs6011.AuxNs3439.computable_lem_31.2.1.comp .fst (Computable.snd.comp .snd))

theorem computable_lem_806 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => auxDef_11829 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computable_lem_640 AuxNs2861.computable_lem_219.to_comp

theorem computable_lem_603 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => auxDef_12372 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computable_lem_67 AuxNs2861.computable_lem_366.to_comp

theorem computable_lem_709 : Computable (AuxNs1893.auxDef_8733 auxDef_11829) :=
  (AuxNs1893.computable_lem_58 computable_lem_806).2.1

theorem computable_lem_247 : Computable (AuxNs1893.auxDef_10037 auxDef_12372) :=
  (AuxNs1893.computable_lem_58 computable_lem_603).1

theorem computable_lem_814 :
    Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      AuxNs5030.auxDef_7861 auxDef_11287 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (AuxNs5030.aux_lem_18466 _ computable_lem_39).1

theorem computable_lem_484 :
    Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      AuxNs5030.auxDef_13405 auxDef_12372 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  AuxNs5030.aux_lem_23064 _ computable_lem_603

theorem computable_lem_396 : Computable (auxDef_10742 AuxNs2861.integerConstant_2) :=
  (aux_lem_25675 _ AuxNs2861.computable_lem_718.to_comp).2.2.1

theorem szpiroConstant_computable : Computable₂ (szpiroFieldSharpConst_2 AuxNs2861.sharpConstant_2) :=
  (aux_lem_13270 _ AuxNs2861.computable_lem_366.to_comp).2.1

end aux_sym_5167.AuxNs2305.AuxNs1442
