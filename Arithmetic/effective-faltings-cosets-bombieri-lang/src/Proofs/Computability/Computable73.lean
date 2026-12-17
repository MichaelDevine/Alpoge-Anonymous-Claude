import Proofs.Computability.Computable77
import Proofs.NumberField.NumberFieldMvpolyDet
import Proofs.Computability.ComputableFinsetSum3
import Proofs.NumberField.NumberFieldPlaceFinrank46
import Proofs.NumberField.NumberFieldFinrankLog28
import Proofs.NumberField.NumberFieldMod28
import Proofs.General.AuxLemmas255
import Proofs.General.AuxLemmas624
import Proofs.Computability.Computable23
import Proofs.Computability.Computable37
import Proofs.Computability.ComputableLe2
import Proofs.General.AuxLemmas416
import Proofs.Computability.Computable76
import Proofs.NumberField.NumberFieldPlaceMatrixEq7
import Proofs.NumberField.NumberFieldPlaceIdealNeZero3
import Proofs.NumberField.NumberFieldMatrixDetEq8
import Proofs.NumberField.NumberFieldMvpolyMatrixLe35
import Proofs.Computability.Computable75
import Proofs.Finset.FinsetSumLe20
import Proofs.NumberField.NumberFieldPlaceMvpoly106
import Proofs.NumberField.NumberFieldPlaceMatrixLe38
import Proofs.NumberField.NumberFieldPlaceIdeal6
import Proofs.NumberField.NumberFieldMatrixDetLe13
import Proofs.General.AuxLeLemmas86
import Proofs.General.AuxEqLemmas19
import Proofs.NumberField.NumberFieldLog
import Proofs.NumberField.NumberFieldMvpolyNorm3
import Proofs.WittVector.WittMvpolyMatrixMem8
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe9
import Proofs.General.AuxLeLemmas89
import Proofs.WittVector.WittMvpolySubmoduleEq37
import Proofs.NumberField.NumberFieldPlaceFinrankLe58
import Proofs.NumberField.NumberFieldPlaceSubmoduleMem
import Proofs.NumberField.NumberFieldPlaceComplexLe
import Proofs.Matrix.MatrixDetFinrankEq15
import Proofs.NumberField.NumberFieldFinrankLogLe17
import Proofs.NumberField.NumberFieldPlaceMatrixLe37
import Proofs.NumberField.NumberFieldPlaceMatrixLe31
import Proofs.Matrix.MatrixLinIndepComplexEq
import Proofs.NumberField.NumberFieldPlacePolyLe5
import Proofs.NumberField.NumberFieldPlaceMatrixLe32
import Proofs.NumberField.NumberFieldPlaceMatrix31
import Proofs.NumberField.NumberFieldPlaceValuationLt3
import Proofs.NumberField.NumberFieldPlaceFinrankLe60
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe8
import Proofs.NumberField.NumberFieldPlaceMatrixLe15
import Proofs.Matrix.MatrixDetFinset19
import Proofs.Matrix.MatrixFinsetSumEq5
import Proofs.NumberField.NumberFieldPlaceMatrix28
import Proofs.NumberField.NumberFieldPlaceMatrixLe36
import Proofs.NumberField.NumberFieldMatrixDet35
import Proofs.NumberField.NumberFieldMatrixDet34
import Proofs.NumberField.NumberFieldPlaceMatrixLe30
import Proofs.Galois.GaloisNumberFieldPlaceEq4
import Proofs.NumberField.NumberFieldPlaceFinrankEq12
import Proofs.NumberField.NumberFieldPlaceMatrixEq12
import Proofs.NumberField.NumberFieldPlaceMatrix34
import Proofs.NumberField.NumberFieldPlaceIdealLe8
import Proofs.NumberField.NumberFieldPlaceMatrixLe28
import Proofs.NumberField.NumberFieldPlaceEqZero
import Proofs.NumberField.NumberFieldPlaceFinrankLt9
import Proofs.NumberField.NumberFieldPlaceMatrix24
import Proofs.NumberField.NumberFieldPlaceMatrixLe41
import Proofs.NumberField.NumberFieldMod30
import Proofs.Computability.Computable65
import Proofs.Computability.Computable66
import Proofs.NumberField.NumberFieldPlaceMatrixEq8
import Proofs.NumberField.NumberFieldMatrixFinsetNeZero
import Proofs.NumberField.NumberFieldPlaceMatrix22
import Proofs.WittVector.WittMvpolyMatrixLe4
import Proofs.WittVector.WittMvpolyPolyExists
import Proofs.WittVector.WittMvpolyMatrix51
import Proofs.WittVector.WittMvpolyPoly46
import Proofs.General.AuxLemmas984
import Proofs.WittVector.WittMvpolyMatrixEq14
import Proofs.WittVector.WittMvpolyMatrixMem7
import Proofs.NumberField.NumberFieldPlaceMatrix33

namespace aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_5167.E

def aux_decl_1021 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := aux_decl_882 (aux_decl_534 (aux_decl_962 aux_sym_9577 aux_sym_10515) aux_decl_933)

def auxDef_5959 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := auxDef_4530 aux_decl_1021

def auxDef_4148 (n R d t : ℕ) : ℕ :=
  max (auxDef_7946 aux_decl_1021 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) (fun _ _ d => d) aux_decl_523 n R d t) (auxDef_7266 n)

theorem aux_lem_6571 : wittMvpolyMatrixDef :=
  aux_lem_7608 aux_lem_30317 aux_lem_3391 aux_lem_29870 aux_lem_4455
  aux_lem_1903 aux_lem_26957 aux_lem_27619

theorem aux_lem_25980 : numberFieldPlaceMatrixDef_4 aux_decl_933 :=
  aux_lem_1385 _ _ _ aux_lem_3617
    (aux_lem_14825 (aux_lem_29796 aux_lem_19191 aux_lem_16338)
      aux_lem_14327)
    (aux_lem_33522 aux_lem_22458 aux_lem_32249 aux_lem_8439) aux_lem_26198 aux_lem_15484 aux_lem_16338

theorem aux_lem_18664 : numberFieldPlaceFinrankDef_42 (aux_decl_637 aux_decl_688) :=
  aux_lem_14650 aux_lem_21651 aux_lem_24958

theorem aux_lem_21566 : numberFieldPlaceFinrankDef_34 aux_decl_475 := aux_lem_5239 aux_lem_21651

theorem aux_lem_30137 : numberFieldPlaceFinrankDef_36 (aux_decl_465 aux_decl_475) := aux_lem_7752 aux_lem_21566

section

theorem aux_lem_30675 : wittMatrixDetDef_12 :=
  aux_lem_3538 aux_lem_6571 aux_lem_15534 aux_lem_27354 aux_lem_1903

theorem aux_lem_8660 : numberFieldPlaceMatrixDef_2 aux_decl_1021 :=
  aux_lem_21883 aux_lem_1948 aux_lem_2367 aux_lem_18151 aux_lem_22372 aux_lem_5722
    aux_lem_17355 aux_lem_25980 (aux_lem_30675) aux_lem_9949

theorem aux_lem_14607 : numberFieldPlaceMatrixDef_5 auxDef_5959 := aux_lem_7481 _ (aux_lem_8660)

theorem aux_lem_30499 : auxDef_8861 (auxDef_7946 auxDef_5959 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) (fun _ _ d => d) aux_decl_523) :=
  aux_lem_17227 (aux_lem_14607) aux_lem_6196 aux_lem_2072 aux_lem_25581 aux_lem_21566 aux_lem_18664 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_lem_30137 aux_lem_5229 aux_lem_30800 aux_lem_6518
    aux_lem_13854

theorem aux_lem_11660 : auxDef_14015 := fun n R d t hn => ⟨_, aux_lem_30499 n R d t hn⟩

theorem aux_lem_4359 : auxDef_3766 (auxDef_1348 auxDef_5959 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) (fun _ _ d => d) aux_decl_523 auxDef_6108) :=
  aux_lem_32333 (aux_lem_14607) aux_lem_6196 aux_lem_2072 aux_lem_25581 aux_lem_21566 aux_lem_18664 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_lem_30137 aux_lem_5229 aux_lem_30800 aux_lem_6518
    aux_lem_13854 aux_lem_2816 aux_lem_28772
    aux_lem_31056 aux_lem_29904 aux_lem_32970

theorem aux_lem_6618 : auxDef_12020 := fun n R d t hn => ⟨_, aux_lem_4359 n R d t hn⟩

theorem aux_lem_9752 : auxDef_11875 (auxDef_7946 auxDef_5959 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) (fun _ _ d => d) aux_decl_523) auxDef_10848 :=
  aux_lem_3611 (aux_lem_14607) aux_lem_6196 aux_sym_5066 aux_lem_25581 aux_lem_21566 aux_lem_18664 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_lem_30137 aux_lem_2925 aux_lem_30800
    aux_lem_6518 aux_lem_13854 aux_lem_5927

theorem aux_lem_31674 : auxDef_7995 :=
  ⟨auxDef_10848, fun n R d t hn => ⟨_, aux_lem_9752 n R d t hn⟩⟩

theorem aux_lem_22170 : auxDef_10765 (auxDef_7946 aux_decl_1021 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) (fun _ _ d => d) aux_decl_523) auxDef_7266 :=
  aux_lem_30091 (aux_lem_8660) aux_lem_29856 aux_lem_23425 aux_lem_25581 aux_lem_21566 aux_lem_18664 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_lem_30137 aux_lem_2925
    aux_lem_30800 aux_lem_6518 aux_lem_13854

theorem aux_lem_15817 : auxDef_1097 :=
  ⟨auxDef_7266, fun n R d t hn => ⟨_, aux_lem_22170 n R d t hn⟩⟩

theorem aux_lem_11629 : auxDef_11370 (auxDef_4148) :=
  aux_lem_22479 (aux_lem_8660) aux_lem_29856 aux_lem_23425 aux_lem_25581 aux_lem_21566 aux_lem_18664 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_lem_30137 aux_lem_2925
    aux_lem_30800 aux_lem_6518 aux_lem_13854 aux_lem_5927

theorem aux_lem_24723 : auxDef_1735 := fun n R d t hn => ⟨_, aux_lem_11629 n R d t hn⟩

theorem aux_lem_26306 : auxDef_9189 (aux_decl_823 aux_decl_1021 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) aux_decl_523) :=
  aux_lem_14679 (aux_lem_8660) aux_lem_29856 aux_lem_8481 aux_lem_25581 aux_lem_21566 aux_lem_18664 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_lem_30137 aux_lem_13854
    aux_lem_1164

theorem aux_lem_31882 : auxDef_11343 := fun n d t hn => ⟨_, aux_lem_26306 n d t hn⟩

theorem aux_lem_27777 : auxDef_7604 (aux_decl_815 (aux_decl_823 aux_decl_1021 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) aux_decl_523)) :=
  aux_lem_32580 (aux_lem_26306) aux_lem_26932 aux_lem_1290 aux_lem_22149
    aux_lem_21997

theorem aux_lem_30774 : auxDef_7248 := fun n d t hn => ⟨_, aux_lem_27777 n d t hn⟩

theorem aux_lem_31143 : auxDef_376 (auxDef_8167 (auxDef_4148) auxDef_11959) :=
  aux_lem_33525 (aux_lem_11629) aux_lem_17043 aux_lem_31199 aux_lem_30123 aux_lem_21997

theorem aux_lem_3135 : auxDef_12570 := fun n q d t hn => ⟨_, aux_lem_31143 n q d t hn⟩

end

theorem computable_lem_404 : Computable aux_sym_10515 := AuxNs377.aux_lem_6262 AuxNs377.aux_lem_13508 AuxNs377.aux_lem_6421

theorem computable_lem_530 : Computable (aux_decl_962 aux_sym_9577 aux_sym_10515) :=
  show Computable fun k => (aux_sym_9577 (aux_sym_10515 k) + 1) * (aux_sym_10515 k + 1) from
    aux_sym_828 (aux_sym_10502 (aux_sym_5167.AuxNs191.computable_lem_474.comp computable_lem_404) (aux_sym_435 1)) (aux_sym_10502 computable_lem_404 (aux_sym_435 1))

theorem computable_lem_635 : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (computable_lem_7 (aux_sym_828 Computable.fst (computable_lem Computable.fst (aux_sym_435 1))) (aux_sym_435 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem computable_lem_9 : Computable fun p : ℕ × ℕ × ℕ => aux_decl_475 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2 + 2)) from
    aux_sym_828 (aux_sym_435 6) (aux_sym_828 (aux_sym_828 (aux_lem_67 (aux_sym_10502 Computable.fst (aux_sym_435 1)) (aux_sym_435 2))
      (aux_lem_67 (aux_sym_10502 (Computable.snd.comp Computable.snd) (aux_sym_435 1)) (aux_sym_435 2)))
      (aux_sym_10502 (aux_sym_10502 (aux_lem_67 (Computable.fst.comp Computable.snd) Computable.fst) (Computable.snd.comp Computable.snd))
        (aux_sym_435 2)))

theorem computable_lem_851 :
    Computable fun p : ℕ × ℕ × ℕ => aux_decl_637 aux_decl_688 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 + 1)) from
    aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_lem_67 (aux_sym_435 2) Computable.fst) Computable.fst) (aux_lem_67 Computable.fst (aux_sym_435 2)))
      (aux_sym_828 Computable.fst (aux_sym_828 (aux_sym_828 (aux_sym_435 2) (Computable.snd.comp Computable.snd))
        (aux_sym_10502 (Computable.snd.comp Computable.snd) (aux_sym_435 1))))

theorem computable_lem_213 : Computable fun p : ℕ × ℕ × ℕ => aux_decl_465 aux_decl_475 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * aux_decl_475 p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    aux_sym_10502 (aux_sym_828 Computable.fst computable_lem_9)
      (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 16) (aux_sym_10502 (aux_lem_67 (Computable.fst.comp Computable.snd) Computable.fst) (aux_sym_435 1)))
        (aux_lem_67 (aux_sym_435 2) Computable.fst)) (aux_lem_67 (aux_sym_10502 Computable.fst (aux_sym_435 1)) (aux_sym_435 3)))

theorem computable_lem_415 : Computable fun p : ℕ × ℕ => auxDef_11959 p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    aux_sym_828 (aux_sym_828 (aux_sym_435 2) (computable_lem_847 (aux_sym_10502 Computable.fst (aux_sym_435 1)))) (aux_lem_67 Computable.snd (aux_sym_10502 Computable.fst (aux_sym_435 2)))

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

theorem computable_lem_312 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => aux_decl_1021 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  aux_lem_28300 _ aux_decl_933 computable_lem_530 aux_lem_32141

theorem computable_lem_239 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => auxDef_5959 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  aux_sym_10502 (computable_lem_633 (C := aux_decl_1021) computable_lem_312 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
        (aux_sym_435 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (aux_sym_828 (aux_sym_435 2) (aux_sym_10502 (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (aux_sym_435 1)))

theorem computable_lem_697 :
    Computable fun p : ℕ × ℕ × ℕ => aux_decl_823 aux_decl_1021 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) aux_decl_523 p.1 p.2.1 p.2.2 :=
  computable_lem_490 (Cₛ := fun _ _ _ => 0) computable_lem_312 computable_lem_9 computable_lem_851 computable_lem_213 (Computable.const 0) computable_lem_426 Computable.fst
    (aux_sym_10502 Computable.fst (aux_sym_435 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

theorem computable_lem_848 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => auxDef_4148 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (computable_lem_490 computable_lem_312 computable_lem_9 computable_lem_851 computable_lem_213 computable_lem_560 computable_lem_426 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (computable_lem_333.comp Computable.fst)


theorem aux_lem_2094 : computableDef_46 :=
  of_computable_lem_37 computable_lem_239 computable_lem_9 computable_lem_851 computable_lem_213 computable_lem_560 computable_lem_426 (aux_lem_14607) aux_lem_6196 aux_lem_2072
    aux_lem_25581 aux_lem_21566 aux_lem_18664 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_lem_30137 aux_lem_5229 aux_lem_30800 aux_lem_6518 aux_lem_13854

theorem aux_lem_32725 : computableDef_155 :=
  of_computable_lem_53 computable_lem_239 computable_lem_9 computable_lem_851 computable_lem_213 computable_lem_560 computable_lem_426 computable_lem_526 (aux_lem_14607) aux_lem_6196 aux_lem_2072
    aux_lem_25581 aux_lem_21566 aux_lem_18664 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_lem_30137 aux_lem_5229 aux_lem_30800 aux_lem_6518 aux_lem_13854
    aux_lem_2816 aux_lem_28772 aux_lem_31056 aux_lem_29904
    aux_lem_32970

theorem aux_lem_20743 : computableDef_83 :=
  of_computable_lem_25 computable_lem_239 computable_lem_9 computable_lem_851 computable_lem_213 computable_lem_560 computable_lem_426 (aux_lem_14607) aux_lem_6196 aux_sym_5066
    aux_lem_25581 aux_lem_21566 aux_lem_18664 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_lem_30137 aux_lem_2925 aux_lem_30800 aux_lem_6518 aux_lem_13854
    aux_lem_5927

theorem aux_lem_12639 : computableDef_117 :=
  of_computable_lem_12 computable_lem_312 computable_lem_9 computable_lem_851 computable_lem_213 computable_lem_560 computable_lem_426 (aux_lem_8660) aux_lem_29856
    aux_lem_23425 aux_lem_25581 aux_lem_21566 aux_lem_18664 aux_lem_7943 aux_lem_17240 aux_lem_29271 aux_lem_11065 aux_lem_30137 aux_lem_2925 aux_lem_30800 aux_lem_6518
    aux_lem_13854

theorem aux_lem_30458 : computableDef_56 :=
  ⟨fun p => auxDef_4148 p.1 p.2.1 p.2.2.1 p.2.2.2, computable_lem_848, aux_lem_11629⟩

theorem aux_lem_33494 : computableDef_32 :=
  ⟨fun p => aux_decl_823 aux_decl_1021 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) aux_decl_523 p.1 p.2.1 p.2.2, computable_lem_697, aux_lem_26306⟩

theorem aux_lem_30225 : computableDef_71 :=
  ⟨fun p => aux_decl_815 (aux_decl_823 aux_decl_1021 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) aux_decl_523) p.1 p.2.1 p.2.2,
    aux_sym_10502 (computable_lem_465 (C := aux_decl_823 aux_decl_1021 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475) aux_decl_523) (computable_lem_697) Computable.fst
        (Computable.fst.comp Computable.snd)
        (aux_sym_828 (aux_sym_10502 (Computable.snd.comp Computable.snd) (aux_sym_435 1)) (aux_sym_10502 computable_lem_635 (aux_sym_435 1))))
      (aux_sym_828 (aux_sym_828 (aux_sym_435 2) Computable.fst) Computable.fst),
    aux_lem_27777⟩

set_option maxHeartbeats 2000000 in
theorem of_computable_lem_35 {C_c : ℕ → ℕ → ℕ} (hP : numberFieldPlaceFinrankDef_56 C_c) (hc : Computable fun p : ℕ × ℕ => C_c p.1 p.2) :
    computableDef_13 := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => auxDef_4148 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    computable_lem_101 (C := auxDef_4148) computable_lem_848 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) (Computable.snd.comp (Computable.snd.comp Computable.snd))) (aux_sym_435 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 2) (aux_sym_10502 (Computable.snd.comp (Computable.snd.comp Computable.snd)) (aux_sym_435 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (aux_sym_435 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (auxDef_4148 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1) :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => auxDef_8167 auxDef_4148 C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold auxDef_8167; rfl
  exact ⟨_, hM', aux_lem_33525 aux_lem_11629 hP aux_lem_31199 aux_lem_30123 aux_lem_21997⟩

theorem aux_lem_9953 : computableDef_13 := of_computable_lem_35 aux_lem_17043 computable_lem_415

end

end aux_sym_5167.AuxNs191.AuxNs380
