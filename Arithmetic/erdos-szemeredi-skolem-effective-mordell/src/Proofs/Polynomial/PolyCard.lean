module
public import Proofs.Finset.FinsetSum18
public import Proofs.General.Log7
public import Proofs.Submodule.SubmoduleFinsetSumMem
public import Proofs.General.ExpLog2
public import Proofs.WittVector.WittPrimeCoeffEq
public import Proofs.Polynomial.PolyFinsetCard4
public import Proofs.Polynomial.PolyListEval
public import Proofs.NumberField.NumberFieldPlaceFinrank27
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq28
public import Proofs.Polynomial.PolySubmoduleFinsetIff
public import Proofs.Submodule.SubmoduleFinsetSumEq
public import Proofs.WittVector.WittMvpolyPrimeEq6
public import Proofs.WittVector.WittPolyCoeff
public import Proofs.Polynomial.PolyAlgHomPrimeMem
public import Proofs.Finset.FinsetCardMem
public import Proofs.Polynomial.PolySubmoduleFinsetIff2
public import Proofs.Finset.FinsetCardLe7
public import Proofs.Polynomial.PolyRingHomAlgHomEq4
public import Proofs.Polynomial.PolyListAeval
public import Proofs.Polynomial.PolyAlgHomListEq
public import Proofs.NumberField.NumberFieldPlaceIdealLe7
public import Proofs.Polynomial.PolyLinearMapAlgHom2
public import Proofs.LinearMap.LinearMapAlgHomListNeZero
public import Proofs.WittVector.WittPolyLinearMap

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open Polynomial

theorem aux_lem_32785 : primeDef_184 := aux_lem_19193

theorem aux_lem_6945 : auxDef_1842 := aux_lem_22339 aux_lem_32785

theorem aux_lem_1420 : wittPrimeCoeffDef_22 := aux_lem_18707 aux_lem_32785

theorem aux_lem_33300 : wittPolyPrimeDef_6 := aux_lem_29616 aux_lem_6945 aux_lem_1420

theorem aux_lem_13871 : wittPrimeCoeffDef_18 := aux_lem_25668 aux_lem_1420

theorem aux_lem_19070 : finsetSumProdDef_3 := aux_lem_10888

theorem aux_lem_25398 : polyDef_125 := aux_lem_4392

theorem aux_lem_15909 : polyEvalDef_18 := aux_lem_24065 aux_lem_19070

theorem aux_lem_17848 : polyFinsetCardDef_9 := aux_lem_30683 aux_lem_25398 aux_lem_15909

theorem aux_lem_21117 : polyPrimeDef_4 :=
  aux_lem_31134 aux_lem_19070 aux_lem_25398 aux_lem_15909

theorem aux_lem_30371 : finsetSumDef_13 := aux_lem_2970

theorem aux_lem_850 : polyRingHomListDef := aux_lem_26575 aux_lem_15909

theorem aux_lem_18713 : cardDef_5 := aux_lem_16827

theorem aux_lem_2637 : finsetDef_105 := aux_lem_9413

theorem aux_lem_3338 : ringHomAlgHomFinsetDef := aux_lem_26532

theorem aux_lem_17637 : numberFieldPlaceFinrankDef_29 := aux_lem_18532

theorem aux_lem_17942 : logDef_56 := aux_lem_14005

theorem aux_lem_29401 : auxDef_3725 := aux_lem_14166

theorem aux_lem_31838 : finsetDef_310 := by
  intro ι _ _ L _ v a ha hna i
  refine aux_lem_2637 ι L v a 1 1 ha le_rfl ((aux_lem_18713 ι L v a ha).2 hna) (fun x y h => ?_) i
  rw [one_mul] at h ⊢
  exact (hna x y).trans (max_le le_rfl h)

theorem aux_lem_732 : finsetCardDef_54 := by
  intro ι _ _ L _ v a ha i
  refine aux_lem_2637 ι L v a (Fintype.card ι) (Fintype.card ι + 1) ha (by linarith)
    (aux_lem_18713 ι L v a ha).1 (fun x y h => ?_) i
  calc v (x + y) ≤ v x + v y := v.add_le x y
    _ ≤ (Fintype.card ι + 1) * v x := by linarith

theorem aux_lem_2956 : numberFieldPlaceIdealDef_11 := aux_lem_31120

theorem aux_lem_22605 : linearMapAlgHomListDef := aux_lem_30283

theorem aux_lem_17046 : polyLinearMapListDef_2 := aux_lem_3943 aux_lem_22605

theorem aux_lem_31253 : polyLinearMapListDef := aux_lem_3824 aux_lem_17046

theorem aux_lem_21133 : linearMapAlgHomFinsetDef := aux_lem_17278

theorem aux_lem_21693 : wittLinearMapAlgHomDef :=
  aux_lem_32498 aux_lem_6945 aux_lem_1420 aux_lem_33300 aux_lem_19070 aux_lem_25398
    aux_lem_15909 aux_lem_17848 aux_lem_21117 aux_lem_850 aux_lem_31253
    aux_lem_21133 aux_lem_3338

def AuxNs2057.aux_decl_80 {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : AuxNs2057 k A) : AuxNs2057 k A[X] where
  level := polySubmoduleCoeffDef F
  mono := (aux_lem_25398 k A F).1
  one_mem := (aux_lem_25398 k A F).2.1
  mul_mem {m n a b} ha hb := (aux_lem_25398 k A F).2.2 m n a b ha hb

end aux_sym_5167.aux_sym_3096.AuxNs150
