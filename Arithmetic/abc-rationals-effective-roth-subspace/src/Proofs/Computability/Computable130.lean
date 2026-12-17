import Proofs.NumberField.NumberFieldFinrankLog42
import Proofs.NumberField.NumberFieldMod44
import Proofs.Computability.Computable140
import Proofs.Computability.Computable133
import Proofs.NumberField.NumberFieldPlaceMatrixEq16
import Proofs.NumberField.NumberFieldPlaceIdealNeZero5
import Proofs.NumberField.NumberFieldMatrixDetEq20
import Proofs.NumberField.NumberFieldMvpolyMatrixLe41
import Proofs.Finset.FinsetSumLe29
import Proofs.NumberField.NumberFieldPlaceMvpolyEqZero7
import Proofs.NumberField.NumberFieldPlaceIdeal8
import Proofs.General.AuxLeLemmas142
import Proofs.General.AuxEqLemmas34
import Proofs.NumberField.NumberFieldLog13
import Proofs.NumberField.NumberFieldMvpolyNorm4
import Proofs.WittVector.WittMvpolyMatrixMem14
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe10
import Proofs.General.AuxLeLemmas150
import Proofs.NumberField.NumberFieldPlaceSubmoduleMem2
import Proofs.NumberField.NumberFieldPlaceComplexLe2
import Proofs.Matrix.MatrixDetFinrankEq17
import Proofs.NumberField.NumberFieldFinrankLogLe22
import Proofs.NumberField.NumberFieldPlaceMatrixLe52
import Proofs.NumberField.NumberFieldPlaceMatrixLe50
import Proofs.Matrix.MatrixLinIndepComplexEq2
import Proofs.NumberField.NumberFieldPlaceMatrixLe53
import Proofs.NumberField.NumberFieldPlaceMatrix38
import Proofs.NumberField.NumberFieldPlaceValuationLt5
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe12
import Proofs.NumberField.NumberFieldPlaceMatrix54
import Proofs.NumberField.NumberFieldMatrixDet51
import Proofs.NumberField.NumberFieldMatrixDet53
import Proofs.Galois.GaloisNumberFieldPlaceEq8
import Proofs.NumberField.NumberFieldPlaceFinrankEq41
import Proofs.NumberField.NumberFieldPlaceMatrixEq18
import Proofs.NumberField.NumberFieldPlaceMatrix43
import Proofs.NumberField.NumberFieldPlaceMatrixLe46
import Proofs.NumberField.NumberFieldPlaceEqZero2
import Proofs.NumberField.NumberFieldPlaceFinrankLt10
import Proofs.NumberField.NumberFieldPlaceMatrix47
import Proofs.NumberField.NumberFieldPlaceMatrixLe44
import Proofs.NumberField.NumberFieldMod45
import Proofs.Computability.Computable139
import Proofs.NumberField.NumberFieldMatrixFinsetNeZero2
import Proofs.NumberField.NumberFieldPlaceMatrix39
import Proofs.WittVector.WittMvpolyMatrixMem17
import Proofs.WittVector.WittMvpolyPolyExists2
import Proofs.WittVector.WittMvpolyPoly63
import Proofs.General.AuxLemmas1331
import Proofs.WittVector.WittMvpolyMatrixEq26
import Proofs.WittVector.WittMvpolyMatrixMem16
import Proofs.NumberField.NumberFieldPlaceMatrix49
import Proofs.Computability.Computable133
import Proofs.Computability.ExpComputableProd2

namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_5167.E

def auxDef_5971 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := aux_decl_882
    (aux_decl_534 (aux_decl_962 auxDef_9532 AuxNs4956.auxDef_10304)
    aux_decl_933)

def auxDef_11122 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := auxDef_4530 auxDef_5971

def auxDef_3909 (n R d t : ℕ) : ℕ :=
  max (auxDef_7946 auxDef_5971 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) (fun _ _ d =>
      d) aux_decl_523 n R d t) (auxDef_7266 n)

theorem aux_lem_27152 : wittMvpolyMatrixDef :=
  aux_lem_12174 aux_lem_30317 aux_lem_3391 aux_lem_29870
      aux_lem_4455
  aux_lem_1903 aux_lem_26957 aux_lem_27619

theorem aux_lem_25980 : numberFieldPlaceMatrixDef_4 aux_decl_933 :=
  aux_lem_1385 _ _ _ aux_lem_3617
    (aux_lem_14825 (aux_lem_29796 aux_lem_19191 aux_lem_16338)
      aux_lem_14327)
    (aux_lem_33522 aux_lem_22458 aux_lem_32249 aux_lem_8439) aux_lem_26198
        aux_lem_15484 aux_lem_16338

theorem aux_lem_32778 : numberFieldPlaceFinrankDef_39 (aux_decl_637 aux_decl_688) :=
  aux_lem_14650 aux_lem_21651 aux_lem_24958

theorem aux_lem_3939 : numberFieldPlaceFinrankDef_75 aux_decl_475 := aux_lem_5239 aux_lem_21651

theorem aux_sym_2534 : numberFieldPlaceFinrankDef_18 (aux_decl_465 aux_decl_475) := aux_lem_7752 aux_lem_3939

section

theorem aux_lem_18393 : wittMatrixDetDef_12 :=
  aux_lem_3538 aux_lem_27152 aux_lem_15534 aux_lem_27354 aux_lem_1903

theorem aux_lem_22481 : numberFieldPlaceMatrixDef_2 auxDef_5971 :=
  aux_lem_21883 aux_lem_18504 AuxNs4956.aux_lem_21518
      aux_lem_18151 aux_lem_22372
      aux_lem_5722
    aux_lem_17355 aux_lem_25980 (aux_lem_18393)
        aux_lem_9949

theorem aux_lem_12253 : numberFieldPlaceMatrixDef_5 auxDef_11122 := aux_lem_7481 _ (aux_lem_22481)

theorem aux_lem_6964 : auxDef_8861 (auxDef_7946 auxDef_11122 aux_decl_475 (aux_decl_637
    aux_decl_688) (aux_decl_465 aux_decl_475) (fun _ _ d => d) aux_decl_523) :=
  aux_lem_17227 (aux_lem_12253) aux_lem_6196 aux_lem_2072 aux_lem_25581 aux_lem_3939
      aux_lem_32778 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_sym_2534
          aux_lem_5229 aux_lem_30800 aux_lem_6518
    aux_lem_13854

theorem aux_lem_4931 : auxDef_14015 := fun n R d t hn => ⟨_, aux_lem_6964 n R d t hn⟩

theorem aux_lem_3473 : auxDef_3766 (auxDef_1348 auxDef_11122 aux_decl_475 (aux_decl_637
    aux_decl_688) (aux_decl_465 aux_decl_475) (fun _ _ d => d) aux_decl_523 auxDef_6108) :=
  aux_lem_32333 (aux_lem_12253) aux_lem_6196 aux_lem_2072 aux_lem_25581 aux_lem_3939
      aux_lem_32778 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_sym_2534
          aux_lem_5229 aux_lem_30800 aux_lem_6518
    aux_lem_13854 aux_lem_2816 aux_lem_28772
    aux_lem_31056 aux_lem_29904 aux_lem_32970

theorem aux_lem_12884 : auxDef_12020 := fun n R d t hn => ⟨_, aux_lem_3473 n R d t hn⟩

theorem aux_lem_5503 : auxDef_11875 (auxDef_7946 auxDef_11122 aux_decl_475 (aux_decl_637
    aux_decl_688) (aux_decl_465 aux_decl_475) (fun _ _ d => d) aux_decl_523) auxDef_10848 :=
  aux_lem_3611 (aux_lem_12253) aux_lem_6196 aux_sym_5066 aux_lem_25581 aux_lem_3939
      aux_lem_32778 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_sym_2534
          aux_lem_2925 aux_lem_30800
    aux_lem_6518 aux_lem_13854 aux_lem_5927

theorem aux_lem_23577 : auxDef_7995 :=
  ⟨auxDef_10848, fun n R d t hn => ⟨_, aux_lem_5503 n R d t hn⟩⟩

theorem aux_lem_33193 : auxDef_10765 (auxDef_7946 auxDef_5971 aux_decl_475
    (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) (fun _ _ d => d) aux_decl_523) auxDef_7266 :=
  aux_lem_30091 (aux_lem_22481) aux_lem_29856 aux_lem_23425 aux_lem_25581
      aux_lem_3939 aux_lem_32778 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065
          aux_sym_2534 aux_lem_2925
    aux_lem_30800 aux_lem_6518 aux_lem_13854

theorem aux_lem_2144 : auxDef_1097 :=
  ⟨auxDef_7266, fun n R d t hn => ⟨_, aux_lem_33193 n R d t hn⟩⟩

theorem aux_lem_2131 : auxDef_11370 (auxDef_3909) :=
  aux_lem_22479 (aux_lem_22481) aux_lem_29856 aux_lem_23425 aux_lem_25581
      aux_lem_3939 aux_lem_32778 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065
          aux_sym_2534 aux_lem_2925
    aux_lem_30800 aux_lem_6518 aux_lem_13854 aux_lem_5927

theorem aux_lem_9240 : auxDef_1735 := fun n R d t hn => ⟨_, aux_lem_2131 n R d t hn⟩

theorem aux_lem_23105 : auxDef_9189 (aux_decl_823 auxDef_5971 aux_decl_475
    (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) aux_decl_523) :=
  aux_lem_14679 (aux_lem_22481) aux_lem_29856 aux_lem_8481 aux_lem_25581
      aux_lem_3939 aux_lem_32778 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065
          aux_sym_2534 aux_lem_13854
    aux_lem_1164

theorem aux_lem_9541 : auxDef_11343 := fun n d t hn => ⟨_, aux_lem_23105 n d t hn⟩

theorem aux_lem_16151 : auxDef_7604 (aux_decl_815 (aux_decl_823 auxDef_5971 aux_decl_475 (aux_decl_637
    aux_decl_688) (aux_decl_465 aux_decl_475) aux_decl_523)) :=
  aux_lem_32580 (aux_lem_23105) aux_lem_26932
      aux_lem_1290 aux_lem_22149
    aux_lem_21997

theorem aux_lem_16083 : auxDef_7248 := fun n d t hn => ⟨_, aux_lem_16151 n d t hn⟩

theorem aux_lem_19296 : auxDef_376 (auxDef_8167 (auxDef_3909) auxDef_11959) :=
  aux_lem_33525 (aux_lem_2131) aux_lem_17043 aux_lem_31199
      aux_lem_30123 aux_lem_21997

theorem aux_lem_18033 : auxDef_12570 := fun n q d t hn => ⟨_, aux_lem_19296 n q d t hn⟩

end

theorem computable_lem_404 : Computable AuxNs4956.auxDef_10304 := AuxNs377.aux_lem_6262 AuxNs377.aux_lem_13508
    AuxNs377.aux_lem_6421

theorem computable_lem_795 : Computable (aux_decl_962 auxDef_9532
    AuxNs4956.auxDef_10304) :=
  show Computable
      fun k => (auxDef_9532 (AuxNs4956.auxDef_10304 k) + 1) *
        (AuxNs4956.auxDef_10304 k + 1) from
    aux_sym_828 (aux_sym_10502 (computable_lem_538.to_comp.comp computable_lem_404) (aux_sym_435 1)) (aux_sym_10502 computable_lem_404
        (aux_sym_435 1))

theorem computable_lem_635 : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (computable_lem_7 (aux_sym_828 Computable.fst (computable_lem Computable.fst (aux_sym_435 1))) (aux_sym_435 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem computable_lem_9 : Computable fun p : ℕ × ℕ × ℕ => aux_decl_475 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2
      + 2)) from
    aux_sym_828 (aux_sym_435 6) (aux_sym_828 (aux_sym_828 (aux_lem_67 (aux_sym_10502 Computable.fst (aux_sym_435 1)) (aux_sym_435 2))
      (aux_lem_67 (aux_sym_10502 (Computable.snd.comp Computable.snd) (aux_sym_435 1)) (aux_sym_435 2)))
      (aux_sym_10502 (aux_sym_10502 (aux_lem_67 (Computable.fst.comp Computable.snd) Computable.fst) (Computable.snd.comp
          Computable.snd))
        (aux_sym_435 2)))

theorem computable_lem_851 :
    Computable fun p : ℕ × ℕ × ℕ => aux_decl_637 aux_decl_688 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 +
      1)) from
    aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_lem_67 (aux_sym_435 2) Computable.fst) Computable.fst) (aux_lem_67 Computable.fst (aux_sym_435 2)))
      (aux_sym_828 Computable.fst (aux_sym_828 (aux_sym_828 (aux_sym_435 2) (Computable.snd.comp Computable.snd))
        (aux_sym_10502 (Computable.snd.comp Computable.snd) (aux_sym_435 1))))

theorem computable_lem_213 : Computable fun p : ℕ × ℕ × ℕ => aux_decl_465 aux_decl_475 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * aux_decl_475 p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    aux_sym_10502 (aux_sym_828 Computable.fst computable_lem_9)
      (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 16) (aux_sym_10502 (aux_lem_67 (Computable.fst.comp Computable.snd) Computable.fst)
          (aux_sym_435 1)))
        (aux_lem_67 (aux_sym_435 2) Computable.fst)) (aux_lem_67 (aux_sym_10502 Computable.fst (aux_sym_435 1)) (aux_sym_435 3)))

theorem computable_lem_415 : Computable fun p : ℕ × ℕ => auxDef_11959 p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    aux_sym_828 (aux_sym_828 (aux_sym_435 2) (computable_lem_847 (aux_sym_10502 Computable.fst (aux_sym_435 1)))) (aux_lem_67 Computable.snd
        (aux_sym_10502 Computable.fst (aux_sym_435 2)))

theorem computable_lem_426 : Computable aux_decl_523 :=
  show Computable fun d : ℕ => 2 * d + 2 from aux_sym_10502 (aux_sym_828 (aux_sym_435 2) Computable.id) (aux_sym_435 2)

theorem computable_lem_526 : Computable auxDef_6108 :=
  show Computable fun d : ℕ => 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2) from
    aux_sym_10502 (aux_sym_828 (aux_sym_435 2) (aux_lem_67 (computable_lem_847 Computable.id) (aux_sym_435 2)))
      (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 2) (computable_lem_847 Computable.id)) (aux_lem_67 Computable.id (aux_sym_435 2)))
        (aux_sym_10502 Computable.id (aux_sym_435 2)))

theorem computable_lem_560 : Computable fun p : ℕ × ℕ × ℕ => (fun _ _ d => d) p.1 p.2.1 p.2.2 :=
  Computable.snd.comp Computable.snd

section

theorem computable_lem_158 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => auxDef_5971 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  aux_lem_28300 _ aux_decl_933 computable_lem_795 aux_lem_32141

theorem computable_lem_149 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => auxDef_11122 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  aux_sym_10502 (computable_lem_633 (C := auxDef_5971) computable_lem_158 Computable.fst (Computable.fst.comp
      Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          Computable.snd))))
        (aux_sym_435 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (aux_sym_828 (aux_sym_435 2) (aux_sym_10502 (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
      (aux_sym_435 1)))

theorem computable_lem_226 :
    Computable fun p : ℕ × ℕ × ℕ => aux_decl_823 auxDef_5971 aux_decl_475 (aux_decl_637
        aux_decl_688) (aux_decl_465 aux_decl_475) aux_decl_523 p.1 p.2.1 p.2.2 :=
  computable_lem_490 (Cₛ := fun _ _ _ => 0) computable_lem_158 computable_lem_9 computable_lem_851
      computable_lem_213 (Computable.const 0) computable_lem_426 Computable.fst
    (aux_sym_10502 Computable.fst (aux_sym_435 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
        Computable.snd)

theorem computable_lem_90 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => auxDef_3909 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (computable_lem_490 computable_lem_158 computable_lem_9 computable_lem_851 computable_lem_213 computable_lem_560
        computable_lem_426 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (computable_lem_333.comp Computable.fst)

theorem aux_lem_1578 : computableDef_46 :=
  of_computable_lem_37 computable_lem_149 computable_lem_9 computable_lem_851 computable_lem_213
      computable_lem_560 computable_lem_426 (aux_lem_12253) aux_lem_6196 aux_lem_2072
    aux_lem_25581 aux_lem_3939 aux_lem_32778 aux_lem_7943 aux_lem_17240 aux_lem_29271
        aux_lem_11065 aux_sym_2534 aux_lem_5229 aux_lem_30800 aux_lem_6518
            aux_lem_13854

theorem aux_lem_19740 : computableDef_155 :=
  of_computable_lem_53 computable_lem_149 computable_lem_9 computable_lem_851 computable_lem_213
      computable_lem_560
      computable_lem_426 computable_lem_526 (aux_lem_12253) aux_lem_6196
          aux_lem_2072
    aux_lem_25581 aux_lem_3939 aux_lem_32778 aux_lem_7943 aux_lem_17240 aux_lem_29271
        aux_lem_11065 aux_sym_2534 aux_lem_5229 aux_lem_30800 aux_lem_6518
            aux_lem_13854
    aux_lem_2816 aux_lem_28772 aux_lem_31056
        aux_lem_29904
    aux_lem_32970

theorem aux_lem_16405 : computableDef_83 :=
  of_computable_lem_25 computable_lem_149 computable_lem_9 computable_lem_851 computable_lem_213
      computable_lem_560 computable_lem_426 (aux_lem_12253) aux_lem_6196 aux_sym_5066
    aux_lem_25581 aux_lem_3939 aux_lem_32778 aux_lem_7943 aux_lem_17240 aux_lem_29271
        aux_lem_11065 aux_sym_2534 aux_lem_2925 aux_lem_30800
            aux_lem_6518 aux_lem_13854
    aux_lem_5927

theorem aux_lem_18963 : computableDef_117 :=
  of_computable_lem_12 computable_lem_158 computable_lem_9 computable_lem_851 computable_lem_213
      computable_lem_560 computable_lem_426 (aux_lem_22481) aux_lem_29856
    aux_lem_23425 aux_lem_25581 aux_lem_3939 aux_lem_32778 aux_lem_7943 aux_lem_17240
        aux_lem_29271 aux_lem_11065 aux_sym_2534 aux_lem_2925
            aux_lem_30800 aux_lem_6518
    aux_lem_13854

theorem aux_lem_20467 : computableDef_56 :=
  ⟨fun p => auxDef_3909 p.1 p.2.1 p.2.2.1 p.2.2.2, computable_lem_90, aux_lem_2131⟩

theorem aux_lem_17773 : computableDef_32 :=
  ⟨fun p => aux_decl_823 auxDef_5971 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475)
      aux_decl_523 p.1 p.2.1 p.2.2, computable_lem_226, aux_lem_23105⟩

theorem aux_lem_29134 : computableDef_71 :=
  ⟨fun p => aux_decl_815 (aux_decl_823 auxDef_5971 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465
      aux_decl_475)
      aux_decl_523) p.1 p.2.1 p.2.2,
    aux_sym_10502 (computable_lem_465 (C := aux_decl_823 auxDef_5971 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465
        aux_decl_475) aux_decl_523) (computable_lem_226) Computable.fst
        (Computable.fst.comp Computable.snd)
        (aux_sym_828 (aux_sym_10502 (Computable.snd.comp Computable.snd) (aux_sym_435 1)) (aux_sym_10502 computable_lem_635 (aux_sym_435 1))))
      (aux_sym_828 (aux_sym_828 (aux_sym_435 2) Computable.fst) Computable.fst),
    aux_lem_16151⟩

set_option maxHeartbeats 2000000 in
theorem of_computable_lem_35 {C_c : ℕ → ℕ → ℕ} (hP : numberFieldPlaceFinrankDef_56 C_c) (hc : Computable fun p : ℕ × ℕ => C_c p.1
    p.2) :
    computableDef_13 := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => auxDef_3909 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    computable_lem_101 (C := auxDef_3909) computable_lem_90 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) (Computable.snd.comp (Computable.snd.comp Computable.snd))) (aux_sym_435 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 2) (aux_sym_10502 (Computable.snd.comp (Computable.snd.comp Computable.snd))
        (aux_sym_435 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (aux_sym_435 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (auxDef_3909 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1)
          :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => auxDef_8167 auxDef_3909 C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold auxDef_8167; rfl
  exact ⟨_, hM', aux_lem_33525 aux_lem_2131 hP aux_lem_31199 aux_lem_30123
      aux_lem_21997⟩

theorem aux_lem_18144 : computableDef_13 := of_computable_lem_35 aux_lem_17043 computable_lem_415

end

end aux_sym_4781.AuxNs4098
