module
public import Proofs.WittSubspace.AmpleCotangentTangent2

@[expose] public section

noncomputable section

namespace Arithmetic2.AmpleCotangent

open NumberField Height Module MvPolynomial

def LogHeightFinrankStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ)
    (g : MvPolynomial (Fin (r + 1)) F), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ s : WittSubspaceNs30 ρ, s.IsMvpolyPolyPropPred130 g →
    ∀ n : ℕ, 0 < n → ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F),
      (∀ j, Tangent2 ρ z (y j)) → eval z g ≠ 0 → matrixDetDef_16 z y ≠ 0 →
        (n + 1 + c) * logHeight z ≤ logHeight (matrixDetDef_16 z y) + C

def MvpolyPolyLogHeightStruct14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (S : Set (Projectivization F (Fin (r + 1) → F))), S.Infinite →
    ∃ n : ℕ, 0 < n ∧ ∀ ε > (0 : ℝ), ∃ (C : ℝ) (S' : Set (Projectivization F (Fin (r + 1) → F))), S' ⊆ S ∧
      S'.Infinite ∧ ∀ P ∈ S', ∃ y : Fin n → Fin (r + 1) → F, matrixDetDef_16 P.rep y ≠ 0 ∧
        logHeight (matrixDetDef_16 P.rep y) ≤ (n + 1 + ε) * logHeight P.rep + C ∧
        ∀ (G : MvPolynomial (Fin (r + 1)) F) (e : ℕ), G.IsHomogeneous e → (∀ Q ∈ S, eval Q.rep G = 0) →
          ∀ j, ∑ l, y j l * eval P.rep (pderiv l G) = 0

def MvpolyPolyLogHeightStruct32 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (b : Fin k) (T : Set (Fin k → F)), T.Infinite →
    (∀ z ∈ T, z b = 1 ∧ ∀ i, z i ≠ 0) →
    ∃ n : ℕ, 0 < n ∧ ∀ ε > (0 : ℝ), ∃ (C : ℝ) (T' : Set (Fin k → F)), T' ⊆ T ∧ T'.Infinite ∧
      ∀ z ∈ T', ∃ y : Fin n → Fin k → F, matrixDetDef_16 z y ≠ 0 ∧
        logHeight (matrixDetDef_16 z y) ≤ (n + 1 + ε) * logHeight z + C ∧
        ∀ G : MvPolynomial (Fin k) F, (∀ w ∈ T, eval w G = 0) → ∀ j, ∑ l, y j l * eval z (pderiv l G) = 0

def LogHeightAbsStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (B : ℝ),
    {P : Projectivization F (Fin (r + 1) → F) | logHeight P.rep ≤ B}.Finite

def IsAbelianHeightsEqPred142 : Prop := LogHeightFinrankStruct6 → MvpolyPolyLogHeightStruct14 → LogHeightAbsStruct → MvpolyPolyAbsStruct28

def IsAbelianHeightsEqPred410 : Prop := MvpolyPolyLogHeightStruct32 → MvpolyPolyLogHeightStruct14

end Arithmetic2.AmpleCotangent
