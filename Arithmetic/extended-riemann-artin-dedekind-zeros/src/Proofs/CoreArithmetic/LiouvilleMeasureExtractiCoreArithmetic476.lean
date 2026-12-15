module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphStruct42Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset matrixDef_658} {E : Finset ℝ}

abbrev coreArithmeticDef_476 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (E : Finset ℝ) (j n : ℕ) (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) :
    (CombinatoricsGraphStruct42 E → Fin n → AbsStruct24 ρ κ I j) → ℚ :=
  poly_tot_deg_mem_of_mvpoly_lem (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (absDef_114 s I E j) n τ

def absDef_160 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (E : Finset ℝ) (j : ℕ) : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℝ
  | .inl false, .inl i => s.β i - integralDef_22 (s.x i) I j
  | _, _ => 0

abbrev coreArithmeticDef_958 (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) (i : κ) : ℕ := τ (.inl false) (.inl i)
abbrev coreArithmeticDef_404 (τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ) (r : ρ) : ℕ := τ (.inl true) (.inr r)

end PlacedTensorLiouville.LiouvilleMeasureExtraction
