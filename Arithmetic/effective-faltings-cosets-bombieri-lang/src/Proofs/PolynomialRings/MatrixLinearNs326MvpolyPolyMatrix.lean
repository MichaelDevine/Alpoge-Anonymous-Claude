module
public import Proofs.AbelianHeights.MatrixLinearNs326MatrixLinearNs724
public import Proofs.AbelianHeights.AmpleCotangentLogHeightFinrank

@[expose] public section

noncomputable section

namespace Arithmetic2.AmpleCotangent.MatrixLinearNs326

open MvPolynomial

def MvpolyPolyMatrixStruct16 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F)
    (G : Matrix (Fin n) (Fin n) F) (c : Fin n → F), (∀ j, Tangent2 ρ z (y j)) →
    ∀ j, Tangent2 ρ z (∑ k, G j k • y k + c j • z)

def MvpolyPolyStruct166 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (g : MvPolynomial (Fin (r + 1)) F) (s : WittSubspaceNs30 ρ), s.IsMvpolyPolyPropPred130 g → ∀ n : ℕ, 0 < n →
    ∃ (N₀ D : ℕ) (τ : Fin D → Fin n → ℤ), 0 < D ∧ IsMvpolyPolySubmoduleExistsPred10 F τ (N₀ + (2 * N₀ + 1) * s.m) ∧
      ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, Tangent2 ρ z (y j)) →
        eval z g ≠ 0 → z b ≠ 0 → matrixDetDef_16 z y ≠ 0 →
        ∃ IsCoreArithmeticExistsPred526 : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1)),
          (matrixMvpolyPolyDef_12 τ fun k => mvpolyPolyMvpolyDef_72 (mvpolyPolyDef_116 s z y b) (primeDef_102 z y) (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2).det ≠ 0

def IsPolynomialRingsEqPred70 : Prop :=
  MvpolyPolyStruct252 → IsFinrankNcardExistsPred4 → MvpolyPolyStruct80 → MvpolyPolySubmoduleStruct16 → MvpolyPolyIdealStruct118 → IsMatrixLinearExistsPred450 → MvpolyPolySubmoduleStruct4 →
    MvpolyPolyStruct166

def MvpolyPolyStruct152 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (s : WittSubspaceNs30 ρ) (n N₀ D : ℕ) (τ : Fin D → Fin n → ℤ),
    IsMvpolyPolySubmoduleExistsPred10 F τ (N₀ + (2 * N₀ + 1) * s.m) → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (v : AbsoluteValue F ℝ) (z : Fin (r + 1) → F)
    (y : Fin n → Fin (r + 1) → F) (b b₀ : Fin (r + 1))
    (IsCoreArithmeticExistsPred526 : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1))),
    (∀ j, Tangent2 ρ z (y j)) → z b ≠ 0 → (∀ l, v (z l) ≤ v (z b)) → matrixDetDef_16 z y ≠ 0 →
      v (matrixMvpolyPolyDef_12 τ fun k => mvpolyPolyMvpolyDef_72 (mvpolyPolyDef_116 s z y b₀) (primeDef_102 z y) (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2).det ^ n *
          v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
        (Λ * cardDef_50 s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
          (⨆ I, v (matrixDetDef_16 z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D) ∧
      (IsNonarchimedean v →
        v (matrixMvpolyPolyDef_12 τ fun k => mvpolyPolyMvpolyDef_72 (mvpolyPolyDef_116 s z y b₀) (primeDef_102 z y) (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2).det ^ n *
            v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
          (cardDef_50 s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
            (⨆ I, v (matrixDetDef_16 z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D))

def IsPolynomialRingsEqPred1212 : Prop :=
  MatrixLinearNs724 → MvpolyPolyMatrixStruct16 → MvpolyPolyMatrixStruct38 → MvpolyPolyStruct80 → MvpolyPolySubmoduleStruct16 → MvpolyPolyFinrankStruct6 → MvpolyPolyFinrankStruct34 →
    ConvexMeasureNs698 → MvpolyPolyStruct152

def IsMatrixLinearEqPred1552 : Prop :=
  MvpolyPolyStruct166 → MvpolyPolyStruct152 → AbelianHeightsNs154 → MvpolyPolyStruct292 → LogHeightFinrankStruct6

end Arithmetic2.AmpleCotangent.MatrixLinearNs326
