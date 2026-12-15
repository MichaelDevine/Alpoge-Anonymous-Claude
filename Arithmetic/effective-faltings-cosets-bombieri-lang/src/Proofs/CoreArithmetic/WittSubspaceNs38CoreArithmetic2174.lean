import Proofs.CoreArithmetic.WittSubspaceNs38MonoLe22
import Proofs.AbelianHeights.ConvexMeasureNs528AbelianHeightsLe
import Proofs.CoreArithmetic.WittSubspaceNs38SubmodulePrime
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart3

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
open Arithmetic2.E.CoreArithmeticNs156

def coreArithmeticDef_2174 (IsLogPrimeEqPred : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ := ((polynomialRingsDef_586 coreArithmeticDef_220 ∘ polynomialRingsDef_226) ∘ size) ∘ IsPrimeEqPred32 IsLogPrimeEqPred

def coreArithmeticDef_2862 (B : ℕ → ℕ) (IsLogPrimeEqPred : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  wittSubspaceDef_570 (IsPrimeEqPred32 IsLogPrimeEqPred) (wittSubspaceDef_570 size (wittSubspaceDef_570 polynomialRingsDef_226
    fun g m => (B (IsMvpolyPolyLePred88 coreArithmeticDef_220 g m) + 1) * IsMvpolyPolyLePred88 coreArithmeticDef_220 g m))

def coreArithmeticDef_1464 (B : ℕ → ℕ) (IsLogPrimeEqPred : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  coreArithmeticDef_2820 (coreArithmeticDef_2174 IsLogPrimeEqPred size) (coreArithmeticDef_2862 B IsLogPrimeEqPred size)

variable {B : ℕ → ℕ} {IsLogPrimeEqPred : ℕ → ℕ → ℕ} {size : ℕ → ℕ}

theorem core_arithmetic_prop_lem_1986 (hB : IsCardLePred14 B) (hA : IsWittSubspaceEqPred376 IsLogPrimeEqPred size) :
    WittSubspaceNs666 (coreArithmeticDef_2174 IsLogPrimeEqPred size) (coreArithmeticDef_2862 B IsLogPrimeEqPred size) :=
  witt_subspace_eq_lem_2170 hB tot_deg_le_lem_24 core_arithmetic_eq_lem_14708 hA (abelian_heights_prop_of_prime_lem_26 Arithmetic2.WittSubspaceWeightNs10.prime_eq_lem_28 IsLogPrimeEqPred)

theorem core_arithmetic_prop_lem_1874 (hB : IsCardLePred14 B) (hA : IsWittSubspaceEqPred376 IsLogPrimeEqPred size) (d n : ℕ) :
    AbcStatement.SharpInequalityAt d (1 / (n + 1)) (coreArithmeticDef_1464 B IsLogPrimeEqPred size d n) :=
  core_arithmetic_prop_lem_3638 (core_arithmetic_prop_lem_1986 hB hA) d n

theorem core_arithmetic_prop_lem_1762 (hA : IsWittSubspaceEqPred376 IsLogPrimeEqPred size) (d n : ℕ) :
    AbcStatement.SharpInequalityAt d (1 / (n + 1)) (coreArithmeticDef_1464 Arithmetic2.E.constantZero IsLogPrimeEqPred size d n) :=
  core_arithmetic_prop_lem_1874 Arithmetic2.core_arithmetic_eq_lem_1372 hA d n

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
