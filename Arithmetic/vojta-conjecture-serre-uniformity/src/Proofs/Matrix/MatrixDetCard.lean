module
public import Proofs.Matrix.MatrixDetLinIndep6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs200.AuxNs2024
open Matrix aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1303
open Fintype (card)

def AuxNs6880 : Prop := ∀ (F ι β : Type) [Field F] [Fintype ι] [Fintype β] [DecidableEq ι]
  [DecidableEq β] (w : AbsoluteValue F ℝ) (A : Matrix ι β F), A.rank = card β →
    ∃ (e : β ↪ ι) (Λ : Matrix ι β F), (A.submatrix e id).det ≠ 0 ∧ A = Λ * A.submatrix e id ∧
      ∀ i j, w (Λ i j) ≤ 1

def matrixDetCardDef_5 : Prop := ∀ (F μ β : Type) [Field F] [Fintype μ] [Fintype β] [DecidableEq μ]
  [DecidableEq β], (∀ (A : Matrix (μ ⊕ β) μ F) (B : Matrix (μ ⊕ β) β F), B.rank < card β →
    (fromCols A B).det = 0) ∧
  ∀ (A : Matrix (μ ⊕ β) μ F) (B Λ : Matrix (μ ⊕ β) β F) (e : β ↪ μ ⊕ β)
    (σ : μ ≃ {i // i ∉ Set.range e}), B = Λ * B.submatrix e id →
    ∃ s : F, s ^ 2 = 1 ∧ (fromCols A B).det =
      s * (B.submatrix e id).det * ((A - Λ * A.submatrix e id).submatrix (fun k ↦ (σ k).1) id).det

def cardOptionSumDef_4 : Prop := ∀ (ι β : Type) [Fintype β] (w : Option Nat.Primes) (x u : ι → ℚ)
  (v : β → ι → ℚ) (c : β → ℚ), AuxNs3116 w 1 x u → (∀ j, AuxNs3116 w 1 x (v j)) →
    (∀ j, aux_sym_5179 w (c j) ≤ 1) →
      AuxNs3116 w 1 x (w.elim ((card β + 1 : ℚ)⁻¹) (fun _ ↦ 1) • (u - ∑ j, c j • v j))

def AuxNs1508 : Prop := ∀ (ι κ μ β : Type) [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ]
  [DecidableEq β] (x : ι → ℚ) (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ)
  (w : Option Nat.Primes) (b₁ b₂ : ℝ),
  (∀ (C' : Matrix β (κ ⊕ μ) ℚ) (C : Matrix β β ℚ),
    (∀ a, AuxNs3116 w 1 x ((C' * fromRows V W + C * U) a)) → aux_sym_5179 w C.det ≤ b₁) →
  (∀ (C' : Matrix μ κ ℚ) (C : Matrix μ μ ℚ),
    (∀ a, AuxNs3116 w 1 x ((C' * V + C * W) a)) → aux_sym_5179 w C.det ≤ b₂) →
  ∀ (C' : Matrix (μ ⊕ β) κ ℚ) (C : Matrix (μ ⊕ β) (μ ⊕ β) ℚ),
    (∀ a, AuxNs3116 w 1 x ((C' * V + C * fromRows W U) a)) →
      aux_sym_5179 w C.det ≤ w.elim ((card β + 1 : ℝ) ^ card μ) (fun _ ↦ 1) * b₁ * b₂

def auxDef_420 : Prop := aux_sym_66.AuxNs1230 → AuxNs6880 → matrixDetCardDef_5 → cardOptionSumDef_4 → AuxNs1508

end aux_sym_5167.V.AuxNs1303.AuxNs200.AuxNs2024
