module
public import Proofs.CoreArithmetic.WittSubspaceNs38WittSubspaceEq
public import Proofs.LinearRecurrence.ArtinGaloisNs2960SymbolsMvpolyPolySupp

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities

def coreArithmeticDef_1888 (d : ℕ) : ℕ := 6 * d * d.factorial ^ 2

def coreArithmeticDef_1056 (d : ℕ) : ℕ := (coreArithmeticDef_1888 d + 1) ^ d

def coreArithmeticDef_768 (d : ℕ) : ℕ := 2 * (d + 2 * coreArithmeticDef_1888 d + 2 * d + d * d + 1 + 3 * coreArithmeticDef_1056 d)

def infPlaceAbsInfPlaceDef (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) * (2 + 2 * coreArithmeticDef_768 b + coreArithmeticDef_1056 b) + coreArithmeticDef_768 b + coreArithmeticDef_1056 b + 2 * b

def tower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ tower k

def coreArithmeticDef_500 (b : ℕ) : ℕ := tower (b + 16)

def core_arithmetic_eq_lem_23710 (ackermannBound : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (ackermannBound (infPlaceAbsInfPlaceDef i) + coreArithmeticDef_500 i + 100 * (i + 1) ^ 5)

def absDef_220 (G : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => monoAbsDef (G b) (2 * absDef_220 G monoAbsDef s (G^[4] b)) + 4 * absDef_220 G monoAbsDef s (G^[4] b) + 2 * G (G b)

def coreArithmeticDef_636 (G : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := absDef_220 G monoAbsDef d (d + 2 * n + 5)

def coreArithmeticDef_608 (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  coreArithmeticDef_636 (core_arithmetic_eq_lem_23710 ackermannBound) (fun b m => 2 * Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38.wittSubspaceDef_570 infPlaceAbsInfPlaceDef monoAbsDef b m) d n

open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 in
def IsMonoLePred6 : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    ArtinGaloisConstantsNs2 G → IsFinrankLogLePred8 G → IsLogHeightFinrankLogLePred2 G → IsGaloisFinrankExistsPred G → IsMvpolyPolyInfPlaceNeZeroPred4 d G monoAbsDef → WittSubspaceNs686 → LinearRecurrenceStruct4 →
    ∀ n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (coreArithmeticDef_636 G monoAbsDef d n)

def WittSubspaceWeightNs2 (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

end Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
