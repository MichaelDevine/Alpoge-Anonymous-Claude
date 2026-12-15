module
public import Proofs.WittSubspace.PolynomialRingsNs1034Rhs

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034
open WittSubspaceNs424 NumberField Height MvPolynomial Module Arithmetic2.V.PolynomialRingsNs106
open Fintype (card)

def LogHeightFinrankStruct14 (S : System) (lead : S.B → S.σ) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.MatrixLinearNs104 x v → S.IsWittSubspaceNeZeroPred14 lead x → S.Exceptional e x ∨ logHeight (S.wittSubspaceDef_430 v) ≤ Arithmetic2.V.PolynomialRingsNs1034.rhs S ε C x

def IsAbelianHeightsLePred96 (G : ℕ → ℕ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (n d : ℕ), S.IsWittSubspaceEqPred1426 lead → card (S.σ ⊕ S.ν) ≤ n → (∀ i, ConvexMeasurePermNs S.β n (S.ρ i)) →
    LogHeightFinrankStruct14 S lead d (1 / (n + 1)) (G (n + d)) (G (n + d))

def abelianHeightsDef_850 (G : ℕ → ℕ) : ℕ → ℕ := G^[99 ^ 3]

def abelianHeightsDef_724 (G : ℕ → ℕ) (d n : ℕ) : ℕ := abelianHeightsDef_850 G (n + d)

end Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034
