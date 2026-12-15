module
public import Proofs.WittSubspace.SharpFormWittSubspaceNs514

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.CutOutInWeight.CoreArithmeticNs1122
open Matrix Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.SharpForm
open Fintype (card)

def MatrixLinearNs2904 : Prop := ∀ (F ι β : Type) [Field F] [Fintype ι] [Fintype β] [DecidableEq ι]
  [DecidableEq β] (w : AbsoluteValue F ℝ) (A : Matrix ι β F), A.rank = card β →
    ∃ (e : β ↪ ι) (Λ : Matrix ι β F), (A.submatrix e id).det ≠ 0 ∧ A = Λ * A.submatrix e id ∧
      ∀ i j, w (Λ i j) ≤ 1

def MatrixDetStruct14 : Prop := ∀ (F μ β : Type) [Field F] [Fintype μ] [Fintype β] [DecidableEq μ]
  [DecidableEq β], (∀ (A : Matrix (μ ⊕ β) μ F) (B : Matrix (μ ⊕ β) β F), B.rank < card β →
    (fromCols A B).det = 0) ∧
  ∀ (A : Matrix (μ ⊕ β) μ F) (B Λ : Matrix (μ ⊕ β) β F) (e : β ↪ μ ⊕ β)
    (σ : μ ≃ {i // i ∉ Set.range e}), B = Λ * B.submatrix e id →
    ∃ s : F, s ^ 2 = 1 ∧ (fromCols A B).det =
      s * (B.submatrix e id).det * ((A - Λ * A.submatrix e id).submatrix (fun k ↦ (σ k).1) id).det

def PrimeSumStruct4 : Prop := ∀ (ι β : Type) [Fintype β] (w : Option Nat.Primes) (x u : ι → ℚ)
  (v : β → ι → ℚ) (c : β → ℚ), WittSubspaceNs514 w 1 x u → (∀ j, WittSubspaceNs514 w 1 x (v j)) →
    (∀ j, padicNormAbsPrimeDef w (c j) ≤ 1) →
      WittSubspaceNs514 w 1 x (w.elim ((card β + 1 : ℚ)⁻¹) (fun _ ↦ 1) • (u - ∑ j, c j • v j))

def SchemesCurvesNs210 : Prop := ∀ (ι κ μ β : Type) [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ]
  [DecidableEq β] (x : ι → ℚ) (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ)
  (w : Option Nat.Primes) (b₁ b₂ : ℝ),
  (∀ (C' : Matrix β (κ ⊕ μ) ℚ) (C : Matrix β β ℚ),
    (∀ a, WittSubspaceNs514 w 1 x ((C' * fromRows V W + C * U) a)) → padicNormAbsPrimeDef w C.det ≤ b₁) →
  (∀ (C' : Matrix μ κ ℚ) (C : Matrix μ μ ℚ),
    (∀ a, WittSubspaceNs514 w 1 x ((C' * V + C * W) a)) → padicNormAbsPrimeDef w C.det ≤ b₂) →
  ∀ (C' : Matrix (μ ⊕ β) κ ℚ) (C : Matrix (μ ⊕ β) (μ ⊕ β) ℚ),
    (∀ a, WittSubspaceNs514 w 1 x ((C' * V + C * fromRows W U) a)) →
      padicNormAbsPrimeDef w C.det ≤ w.elim ((card β + 1 : ℝ) ^ card μ) (fun _ ↦ 1) * b₁ * b₂

def IsCoreArithmeticEqPred56 : Prop := MatrixLinearNs12.WittSubspaceNs188 → MatrixLinearNs2904 → MatrixDetStruct14 → PrimeSumStruct4 → SchemesCurvesNs210

end Arithmetic2.V.SharpForm.CutOutInWeight.CoreArithmeticNs1122
