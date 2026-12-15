module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic2776
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic3642
public import Proofs.AbelianHeights.CorollariesAbelianHeights430
public import Proofs.CoreArithmetic.CorollariesExpLe430

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

theorem core_arithmetic_prop_lem_520 {A : ℕ → ℕ → ℕ} (hA : ∀ d m : ℕ, ArtinGaloisNs1958 d (1 / ((m : ℝ) + 1)) (A d m)) :
    IsSeparableCoeffNatDegLePred6 (coreArithmeticDef_2808 linearRecurrenceDef_98 linearRecurrenceDef_146 A) :=
  core_arithmetic_prop_lem_2440 nat_deg_eq_lem_158 hA

theorem core_arithmetic_eq_of_computable_lem_86 {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => coreArithmeticDef_2808 linearRecurrenceDef_98 linearRecurrenceDef_146 A p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  core_arithmetic_eq_of_computable_lem_64 core_arithmetic_eq_lem_19654.to_comp core_arithmetic_eq_lem_18888.to_comp hA

theorem core_arithmetic_prop_lem_2194 {C' : ℕ → ℕ → ℕ} (hC : ∀ d m : ℕ, SharpInequalityAt d (1 / ((m : ℝ) + 1)) (C' d m)) :
    IsSeparableCoeffNatDegLePred8 (coreArithmeticDef_1956 linearRecurrenceDef_98 linearRecurrenceDef_146 C') :=
  core_arithmetic_prop_lem_2344 nat_deg_eq_lem_158 hC

theorem core_arithmetic_eq_of_computable_lem_4 {C' : ℕ → ℕ → ℕ} (hC : Computable₂ C') :
    Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      coreArithmeticDef_1956 linearRecurrenceDef_98 linearRecurrenceDef_146 C' p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  core_arithmetic_eq_of_computable_lem_24 core_arithmetic_eq_lem_19654.to_comp core_arithmetic_eq_lem_18888.to_comp hC

theorem core_arithmetic_prop_lem_1034 (F : Type) [Field F] [NumberField F] {K : ℕ → ℕ} (hK : IsAbelianHeightsEqPred4 F K) :
    IsSeparableCoeffNatDegLePred2 F (IsCoreArithmeticEqPred2538 linearRecurrenceDef_98 linearRecurrenceDef_146 K) :=
  core_arithmetic_prop_lem_3504 F nat_deg_eq_lem_158 hK

theorem core_arithmetic_eq_of_computable_lem_116 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => IsCoreArithmeticEqPred2538 linearRecurrenceDef_98 linearRecurrenceDef_146 K p.1 p.2.1 p.2.2 :=
  core_arithmetic_eq_of_computable_lem_34 core_arithmetic_eq_lem_19654.to_comp core_arithmetic_eq_lem_18888.to_comp hK

theorem linear_recurrence_eq_lem_960 {K : ℕ → ℕ} (hK : ∀ m : ℕ, NaturalInequalityAt (1 / ((m : ℝ) + 1)) (K m)) :
    IsCoprimeSeparableCoeffNeZeroPred10 (abelianHeightsDef_430 linearRecurrenceDef_98 linearRecurrenceDef_146 K) :=
  abelian_heights_prop_lem_356 nat_deg_eq_lem_158 hK

theorem core_arithmetic_eq_of_computable_lem_58 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => abelianHeightsDef_430 linearRecurrenceDef_98 linearRecurrenceDef_146 K p.1 p.2.1 p.2.2 :=
  abelian_heights_eq_of_computable_lem_8 core_arithmetic_eq_lem_19654.to_comp core_arithmetic_eq_lem_18888.to_comp hK

theorem core_arithmetic_eq_lem_5926 {K : ℕ → ℕ} (hK : ∀ m : ℕ, NaturalInequalityAt (1 / ((m : ℝ) + 1)) (K m)) :
    IsCoprimeSeparableCoeffNeZeroPred2 (fun e H n => abelianHeightsDef_430 linearRecurrenceDef_98 linearRecurrenceDef_146 K e H n + 1) :=
  core_arithmetic_eq_lem_1728 (linear_recurrence_eq_lem_960 hK)

theorem core_arithmetic_prop_lem_1640 {K : ℕ → ℕ} (hK : ∀ m : ℕ, NaturalInequalityAt (1 / ((m : ℝ) + 1)) (K m)) :
    IsSeparableCoeffNatDegNeZeroPred2 (abelianHeightsDef_430 linearRecurrenceDef_98 linearRecurrenceDef_146 K) :=
  core_arithmetic_prop_lem_3056 (linear_recurrence_eq_lem_960 hK)

end Corollaries
