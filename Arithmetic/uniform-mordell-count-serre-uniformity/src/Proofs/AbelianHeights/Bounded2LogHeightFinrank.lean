module
public import Proofs.ArtinGalois.Bounded2MvpolyPolyExists
public import Proofs.ArtinGalois.Bounded2PolyLogHeight
public import Proofs.CoreArithmetic.AbcStatementDiscrFinrankAbs

@[expose] public section

namespace Arithmetic2.V.Bounded2

open AbcStatement NumberField Height Module

def IsLogHeightFinrankNcardExistsPred4 : Prop :=
  ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {z : F | logHeight₁ z ≤ B}.Finite ∧ {z : F | logHeight₁ z ≤ B}.ncard ≤ k

def IsAbelianHeightsEqPred1014 : Prop :=
  IsMvpolyPolyExistsPred154 → IsMvpolyPolyNeZeroPred42 → IsMvpolyPolyEqPred16 → IsArtinGaloisLePred170 → IsArtinGaloisEqPred1714 → IsMvpolyPolyLogHeightExistsPred64 → LogHeightStruct4 →
    IsLogHeightFinrankNcardExistsPred4 → IsAbelianHeightsExistsPred188 → IsDiscrFinrankAbsExistsPred22

end Arithmetic2.V.Bounded2
