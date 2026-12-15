import Proofs.WittSubspace.RelativeFormDefsCoeff90
import Proofs.CoreArithmetic.RelativeFormCoreArithmeticLePart2
import Proofs.CoreArithmetic.RelativeFormSumLt46
import Proofs.CoreArithmetic.RelativeFormCoreArithmeticLe
import Proofs.CoreArithmetic.RelativeFormValuesCoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs138NatDegSum
import Proofs.CoreArithmetic.CoreArithmeticNs138CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs138CoreArithmeticEqPart2
import Proofs.LinearRecurrence.CoreArithmeticNs138CoeffEqZero

namespace Arithmetic2.RelativeForm
open Polynomial Arithmetic2.One Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138

private theorem core_arithmetic_prop_lem_3798 (hU : CoreArithmeticNs572) (hT : CoeffNatDegSumStruct4) (hN : CoreArithmeticNs3858) (hP : LinearRecurrenceNs60)
    (hC : PrimeStruct58) (h₂ : PrimeSumStruct12) (h₃ : PrimeSumStruct8) (hS : CoreArithmeticValuesNs4) : IsWittSubspaceEqPred1474 := by
  intro zmodDef_324 hSp hB L _ _ _ w d n q N ρ g x hn hg IsPolyCoeffNatDegLePred6 hx hx0 hsym hq h_diff_hyp_96 hna hwq hN1 hρ hcong
  have step := hS hC hB hU hT hN (hP hSp zmodDef_324 hU) h₂ h₃
  have base : IsCoeffNatDegExistsPred2 w q N ρ 0 := by
    intro g hg hd _ _ x hx _
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
    exact absurd hx one_ne_zero
  have all : ∀ m ≤ d, IsCoeffNatDegExistsPred2 w q N ρ m := by
    intro m
    induction m with
    | zero => intro _; exact base
    | succ m ih => intro hm; exact step L w q m N ρ hq (by omega) hna hwq hN1 hρ (ih (by omega))
  exact all n hn g hg IsPolyCoeffNatDegLePred6 (fun s hs => hsym s hs) (fun s hs h => hcong s hs h) x hx hx0

theorem core_arithmetic_eq_lem_22948 : IsWittSubspaceEqPred1474 :=
  core_arithmetic_prop_lem_3798 core_arithmetic_eq_lem_15892 core_arithmetic_eq_lem_5814 core_arithmetic_ne_zero_lem_362 linear_recurrence_eq_lem_406 core_arithmetic_le_lem_3974 core_arithmetic_lt_lem_698 core_arithmetic_eq_lem_25176 core_arithmetic_lt_lem_862

end Arithmetic2.RelativeForm
