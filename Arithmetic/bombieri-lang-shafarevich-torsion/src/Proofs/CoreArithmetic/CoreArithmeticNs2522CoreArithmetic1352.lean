import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEqPart2
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspaceEqPart3
import Proofs.AbelianHeights.CoreArithmeticNs2522AbelianHeightsExists
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic538
import Proofs.WittSubspace.CoreArithmeticNs2522LogHeightExists

namespace CoreArithmeticNs2522

open WittSubspaceNs1178 WittSubspaceNs424

def coreArithmeticDef_1352 (d : ℕ) : ℕ := (d + 1 + ((d ^ 2 + 1 + 2 + 2) * d + (d + 1) + (d ^ 2 + 1 + 2) * d)) * d * d

def abelianHeightsDef_184 (B : ℕ) : ℕ := ((IsWittSubspaceLePred60 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum

def coreArithmeticDef_2872 (g N d : ℕ) : ℕ := d * (IsLogHeightNeZeroPred g N + coreArithmeticDef_1352 d) + 1

def coreArithmeticDef_1310 (g N d : ℕ) : ℕ := ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16

def coreArithmeticDef_1804 (g N d c : ℕ) : ℕ :=
  c + (1 + c) * IsMvpolyPolyNeZeroPred g N (1 + abelianHeightsDef_184 (3 ^ (1 + c * 2 + 4 ^ g * d + d))) ^ 2

variable (e C : ℕ → ℕ → ℕ) (g N d : ℕ)

def coreArithmeticDef_1068 : ℕ := coreArithmeticDef_2872 g N d * (IsMvpolyPolyNeZeroPred g N ((List.range (d + 1)).map fun k =>
    wittSubspaceDef_880 (e k) g N (coreArithmeticDef_2872 g N d)).sum ^ 2 + (d * coreArithmeticDef_538 g N + 4 ^ g + 1) * d + 1) +
  d * ((List.range (d + 1)).map fun k =>
    ((List.range (bound (e k) (wittSubspaceDef_612 g N (coreArithmeticDef_2872 g N d)) + 1)).map (C k)).sum).sum

def coreArithmeticDef_522 : ℕ := coreArithmeticDef_1804 g N d (coreArithmeticDef_1068 e C g N d)

def coreArithmeticDef_1794 : ℕ := coreArithmeticDef_522 e C g N (coreArithmeticDef_1310 g N d) + coreArithmeticDef_1310 g N d

def IsComputableNeZeroPred : Prop := ∀ e C : ℕ → ℕ → ℕ,
  (∀ g N d : ℕ, g ≠ 0 → 2 * coreArithmeticDef_1530 g ≤ N →
    (4 ∣ N → (∀ k ≤ d, IsMvpolyPolyFinrankNeZeroPred6 k (e k) (C k)) → CoreArithmeticNs166 g N d (coreArithmeticDef_522 e C g N d) fun _ => True) ∧
      (8 ∣ N → (∀ k ≤ coreArithmeticDef_1310 g N d, IsMvpolyPolyFinrankNeZeroPred6 k (e k) (C k)) →
        IsFinrankMatrixLePred g N d (coreArithmeticDef_1794 e C g N d))) ∧
  (Computable₂ e → Computable₂ C → (Computable fun x : ℕ × ℕ × ℕ => coreArithmeticDef_522 e C x.1 x.2.1 x.2.2) ∧
    Computable fun x : ℕ × ℕ × ℕ => coreArithmeticDef_1794 e C x.1 x.2.1 x.2.2)

end CoreArithmeticNs2522
