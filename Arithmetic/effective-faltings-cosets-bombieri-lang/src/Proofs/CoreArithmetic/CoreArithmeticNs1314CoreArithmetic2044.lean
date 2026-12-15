import Proofs.CoreArithmetic.ExplicitConstantsFormIntegerConstant
import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrenceEqPart2
import Proofs.CoreArithmetic.CorollariesCoreArithmetic520
import Proofs.WittSubspace.CorollariesBoundsPrimeSpectrumCoprime
import Proofs.LinearRecurrence.CorollariesSeparableCoeffNat
import Proofs.CoreArithmetic.CorollariesCoeffNatDegPart3
import Proofs.LinearRecurrence.CorollariesCoprimeAbsNe
import Proofs.CombinatoricsGraph.CorollariesSumEq1822
import Proofs.LinearRecurrence.CorollariesPrimeSubset2
import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart32
import Proofs.CombinatoricsGraph.CorollariesSum538
import Proofs.CoreArithmetic.ArtinGaloisNs2296CoreArithmeticEq

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1314

open AbcStatement Corollaries Corollaries.ArtinGaloisNs2296 NumberField Module

def coreArithmeticDef_2044 : ℕ → ℕ → ℕ := LinearRecurrenceNs154.ExplicitInequalities.linearRecurrenceDef_112 CoreArithmeticNs1844.ExplicitInequalities.coreArithmeticDef_2278

def coreArithmeticDef_2324 (e H n : ℕ) : ℕ := (H + 2) ^ coreArithmeticDef_2044 e n

def coreArithmeticDef_420 (e H n : ℕ) : ℕ := coreArithmeticDef_2324 e H n + 1

def discrFinrankDef (d D : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  IsCoreArithmeticEqPred2538 linearRecurrenceDef_98 linearRecurrenceDef_146 fun n => ExplicitConstantsForm.coreArithmeticDef_1928 d n * D

theorem discr_finrank_eq_lem_4 (F : Type) [Field F] [NumberField F] :
    IsAbelianHeightsEqPred4 F fun n => ExplicitConstantsForm.coreArithmeticDef_1928 (finrank ℚ F) n * (discr F).natAbs := by
  intro n x hx0 hx1
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have diff_on_diff_exists_lem_8 : 1 + Real.log |(discr F : ℝ)| ≤ ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith [Real.log_le_sub_one_of_pos hD]
  refine (ExplicitConstantsForm.core_arithmetic_eq_lem_9692 _ n F rfl x hx0 hx1).trans ?_
  rw [Nat.cast_mul]
  gcongr

theorem poly_eq_lem_2 : IsSeparableCoeffNatDegLePred6 (coreArithmeticDef_2808 linearRecurrenceDef_98 linearRecurrenceDef_146 ExplicitConstantsForm.coreArithmeticDef_1928) :=
  core_arithmetic_prop_lem_520 ExplicitConstantsForm.core_arithmetic_eq_lem_9692

theorem core_arithmetic_eq_lem_12702 :
    IsSeparableCoeffNatDegLePred8 (coreArithmeticDef_1956 linearRecurrenceDef_98 linearRecurrenceDef_146 ExplicitConstantsForm.sharpConstant) :=
  core_arithmetic_prop_lem_2194 ExplicitConstantsForm.core_arithmetic_eq_lem_22906

theorem discr_finrank_prop_lem (F : Type) [Field F] [NumberField F] :
    IsSeparableCoeffNatDegLePred2 F (discrFinrankDef (finrank ℚ F) (discr F).natAbs) :=
  core_arithmetic_prop_lem_1034 F (discr_finrank_eq_lem_4 F)

theorem discr_finrank_prop_lem_2 (F : Type) [Field F] [NumberField F] :
    PrimeSpectrumCoprimeSeparableStruct F (IsPrimeSpectrumFinPlaceIdealNormNeZeroPred (discrFinrankDef (finrank ℚ F) (discr F).natAbs) (finrank ℚ F)) :=
  finrank_prop_lem_22 F (discr_finrank_prop_lem F)

theorem abelian_heights_eq_lem_2666 : IsCoprimeSeparableCoeffNeZeroPred10 coreArithmeticDef_2324 :=
  fun f hf H n hH a b hab coeff_ne_zero_of_val_lem => by
    rw [coreArithmeticDef_2324, Nat.cast_pow]
    exact LinearRecurrenceNs154.ExplicitInequalities.linear_recurrence_eq_lem_394 _ n f hf rfl (H + 2) (Nat.le_add_left 2 H)
      (fun i => (hH i).trans (Int.ofNat_le.2 (Nat.le_add_right H 2))) a b hab coeff_ne_zero_of_val_lem

theorem core_arithmetic_eq_lem_11044 : IsCoprimeSeparableCoeffNeZeroPred2 coreArithmeticDef_420 :=
  core_arithmetic_eq_lem_1728 abelian_heights_eq_lem_2666

theorem core_arithmetic_eq_lem_13642 : IsSeparableCoeffNatDegNeZeroPred2 coreArithmeticDef_2324 :=
  core_arithmetic_prop_lem_3056 abelian_heights_eq_lem_2666

theorem abelianHeightsDef_350 :
    IsSeparableCoeffNatDegLePred20 (linearRecurrenceDef_180 coreArithmeticDef_2324) :=
  linear_recurrence_prop_lem_154 core_arithmetic_eq_lem_13642

theorem core_arithmetic_eq_lem_24728 : IsCoeffNatDegAbsNeZeroPred2 (sumDef_140 coreArithmeticDef_2324) :=
  core_arithmetic_prop_lem_3946 core_arithmetic_eq_lem_13642

theorem core_arithmetic_prop_lem_3268 :
    IsCoprimeAbsNeZeroPred (linearRecurrenceDef_48 coreArithmeticDef_2324) :=
  linear_recurrence_prop_lem_48 abelian_heights_eq_lem_2666

theorem core_arithmetic_eq_lem_7474 : IsSeparableCoeffNatDegNeZeroPred4 (natDegDef_10 coreArithmeticDef_2324) :=
  linear_recurrence_prop_lem_34 abelian_heights_eq_lem_2666

theorem core_arithmetic_prop_lem_3034 :
    IsCombinatoricsGraphLePred80 (IsCombinatoricsGraphEqPred12 ExplicitConstantsForm.integerConstant (sumDef_140 coreArithmeticDef_2324)) :=
  combinatorics_graph_prop_lem_1204 ExplicitConstantsForm.core_arithmetic_eq_lem_4678 core_arithmetic_eq_lem_24728

theorem core_arithmetic_lt_lem_232 {n : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n)
    (mvpoly_poly_tot_deg_le_lem_206 : (l.map Nat.factorial).prod = n.factorial) :
    n < IsCoreArithmeticLePred64 (coreArithmeticDef_2324 2 2 1) (coreArithmeticDef_2324 100 (Nat.factorial 100) 1) :=
  core_arithmetic_lt_lem_758 core_arithmetic_eq_lem_13642 hl mvpoly_poly_tot_deg_le_lem_206

theorem core_arithmetic_le_lem_5024 {n d k y l : ℕ} (h : IsCoprimeLePred12 n d k y l) (artin_galois_exists_lem_838 : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ IsCombinatoricsGraphLePred2 coreArithmeticDef_420 ∧ d ≤ IsCombinatoricsGraphLePred2 coreArithmeticDef_420 ∧ k ≤ IsCombinatoricsGraphLePred2 coreArithmeticDef_420 ∧
      y ≤ IsCombinatoricsGraphLePred2 coreArithmeticDef_420 ∧ l ≤ IsCombinatoricsGraphLePred2 coreArithmeticDef_420 :=
  combinatorics_graph_le_lem_1514 core_arithmetic_eq_lem_11044 h artin_galois_exists_lem_838

theorem core_arithmetic_prop_lem_258 :
    IsSeparableCoeffNatDegLePred18 (coreArithmeticDef_1662 coreArithmeticDef_2324) :=
  core_arithmetic_eq_lem_14424 _ core_arithmetic_eq_lem_13642

theorem core_arithmetic_prop_lem_3910 :
    IsPrimeSeparableCoeffExistsPred (coreArithmeticDef_524 coreArithmeticDef_2324) :=
  core_arithmetic_eq_lem_22188 _ core_arithmetic_eq_lem_13642

theorem core_arithmetic_prop_lem_3668 :
    IsAbsLePred60 (coreArithmeticDef_2700 coreArithmeticDef_2324) :=
  core_arithmetic_eq_lem_6874 _ core_arithmetic_eq_lem_13642

theorem core_arithmetic_eq_lem_2998 :
    IsLinearRecurrenceExistsPred42 fun a => coreArithmeticDef_2700 coreArithmeticDef_2324 a 1 :=
  core_arithmetic_eq_lem_4330 _ core_arithmetic_eq_lem_13642

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1314
