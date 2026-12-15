import Proofs.CoreArithmetic.ConstantFamilyCoreArithmetic800
import Proofs.ConvexMeasure.MatrixLinearNs1650PrimeConvexMeasure1186Part2

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConstantFamily
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

abbrev absDef {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)

def IsConvexMeasureLePred92 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : ConvexMeasureNs860 dep → ℝ → Prop) : Prop :=
  ∀ S : ConvexMeasureNs860 dep, S.P.ε ≤ ε₀ → Q S C

def CardStruct26 : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (primeDef_218 B (N + s)) ≤ (1 + coreArithmeticDef_800 (Fintype.card B) * (s / N)) * volume.real (primeDef_218 B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (MatrixLinearNs2330 τ (c + s) (N + s)) ≤ volume.real (MatrixLinearNs2330 τ c N) + coreArithmeticDef_800 (Fintype.card B) * (s / N) * volume.real (primeDef_218 B N)

def ConvexMeasureStruct54 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  IsConvexMeasureLePred92 dep (coeff_eq_lem_2 (absDef dep)) 1 fun S C => ∃ t, S.GeneralPosition t C

def NcardStruct2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : ConvexMeasureNs860 dep),
  S.prodDef_138 * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ≤
    (matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.prodDef_138 * ((1 + coreArithmeticDef_2748 (absDef dep) * S.P.ε) * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N))

def CardNcardStruct : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : ConvexMeasureNs860 dep), ∃ V' : ℝ,
  S.prodDef_138 * V' ≤ (matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
  V' ≤ volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ∧
  (1 - coreArithmeticDef_1834 (absDef dep) * S.P.ε) * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ≤ V'

def CardStruct132 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : ConvexMeasureNs860 dep)
  (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c : ℝ), MatrixLinearNs1746.ConvexMeasureNs1494 τ →
  MatrixLinearNs1746.IsMatrixDetNeZeroPred8 S τ (c + 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) ≤
    MatrixLinearNs1746.IsMatrixDetNeZeroPred8 S τ c S.P.N + coreArithmeticDef_188 (absDef dep) * S.P.ε * S.X.convexMeasureDef_642 S.P

def CardStruct12 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : ConvexMeasureNs860 dep) t,
  S.GeneralPosition t C₀ → ∀ (τ : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℝ) (c c' : ℝ), MatrixLinearNs1746.ConvexMeasureNs1494 τ →
  c + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) ≤ c' + 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ →
  MatrixLinearNs1746.card_le_of_mvpoly_poly_lem_20 S τ c * matrixLinearDef_900 (S.abelianHeightsDef_4 t) ≤ MatrixLinearNs1746.IsMatrixDetNeZeroPred8 S τ c' S.P.N + absDef_452 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P

def CardAbsStruct2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  IsConvexMeasureLePred92 dep (absDef_302 (absDef dep) C₀) 1 fun S C => ∀ t, S.GeneralPosition t C₀ →
    |Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.X.convexMeasureDef_642 S.P| ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P

def ConvexMeasureStruct72 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  IsConvexMeasureLePred92 dep (absDef_356 (absDef dep) C₀) 1 fun S C => ∀ t, S.GeneralPosition t C₀ →
    matrixLinearDef_900 (⊤ : S.m.N.Sub Unit) - matrixLinearDef_900 (((S.abelianHeightsDef_4 t).pow _).matrixMatrixDef_174 S.coreArithmeticDef_44 ⊔ S.m.lift (S.X.CoreArithmeticNs16 S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.convexMeasureDef_642 S.P

def IsAbsLePred142 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  IsConvexMeasureLePred92 dep C ε₀ fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ Z, S.X.CoreArithmeticNs16 S.P ≤ Z → Z ≤ S.X.M S.P →
    |matrixLinearDef_900 (S.submoduleDef_226 t Z) - (matrixLinearDef_900 Z - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P))| ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P

def ConvexMeasureStruct136 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  IsAbsLePred142 dep C₀ (coreArithmeticDef_1108 (absDef dep) C₀) 1

def ConvexMeasureStruct50 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  IsConvexMeasureLePred92 dep (absDef_34 (absDef dep) C₀) 1 fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ z T θ, (InjSurjStruct dep T).Nonempty →
    ConvexMeasureNs2062.convexMeasureDef_34 (S.submoduleDef_226 t (S.submoduleCardDef z T θ)) (S.submoduleDef_14 t (S.submoduleDef_160 z T θ)) ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P

def ConvexMeasureStruct104 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  IsConvexMeasureLePred92 dep (coreArithmeticDef_554 (absDef dep) C₀) 1 fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WittSubspaceNs1048.ConvexMeasureNs106 dep, 1 / 2 ≤ ω β.1.1) →
    ConvexMeasureNs2062.convexMeasureDef_34 (S.submoduleDef_226 t (S.submoduleDef_106 ω γ)) (S.submoduleDef_14 t (S.submoduleDef_256 ω γ)) ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P

def IsFinrankAbsLePred2 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  IsConvexMeasureLePred92 dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : ArtinGaloisJoinNs α),
    (x.CoreArithmeticNs186 fun a => S.Pair (Z a) (b a)) → (y.CoreArithmeticNs186 fun a => S.Pair (Z a) (b a)) →
    |ConvexMeasureNs2062.rel (x.eval Z) (y.eval Z) - S.X.convexMeasureDef_642 S.P * (finrankSubmoduleDef_6 (x.eval b) (y.eval b) /
      Module.finrank (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N))| ≤ C * (absDef_456 x + absDef_456 y) * S.P.ε * S.X.convexMeasureDef_642 S.P

def ConvexMeasureStruct126 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), IsFinrankAbsLePred2 dep (coreArithmeticDef_2894 (absDef dep)) 1

def CardStruct82 : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) →
  0 < logSqrtDef_6 (Fintype.card B) n ε ∧ 0 < coreArithmeticDef_748 (Fintype.card B) n ε ∧
  ∀ σ, coreArithmeticDef_2326 (Fintype.card B) n ε ≤ σ → ∃ P : ConvexMeasureNs1122, P.A = logSqrtDef_6 (Fintype.card B) n ε * σ ∧
    P.N = ε / logSqrtDef_6 (Fintype.card B) n ε * σ ∧ P.R = sqrtDef_12 (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.ConvexMeasureSitesNs2 j (σ ^ 2) ∧ coreArithmeticDef_748 (Fintype.card B) n ε ≤ P.r * volume.real (primeDef_218 B P.N)

def IsConvexMeasureEqPred98 : Prop := CardStruct26
def IsConvexMeasureEqPred176 : Prop := ConvexMeasureStruct54
def IsConvexMeasureEqPred94 : Prop := CardStruct26 → NcardStruct2
def IsConvexMeasureEqPred124 : Prop := CardStruct26 → CardNcardStruct
def IsConvexMeasureEqPred126 : Prop := CardStruct26 → CardStruct132
def IsConvexMeasureEqPred108 : Prop := CardStruct132 → CardStruct12
def IsConvexMeasureEqPred244 : Prop := NcardStruct2 → CardAbsStruct2
def IsConvexMeasureEqPred116 : Prop := CardNcardStruct → ConvexMeasureStruct72
def IsConvexMeasureEqPred4 : Prop := CardAbsStruct2 → ConvexMeasureStruct72 → ConvexMeasureStruct136
def IsConvexMeasureEqPred12 : Prop := ConvexMeasureStruct136 → CardStruct132 → CardStruct12 → ConvexMeasureStruct50
def IsConvexMeasureEqPred34 : Prop := ConvexMeasureStruct136 → CardAbsStruct2 → CardStruct12 → ConvexMeasureStruct104
def IsConvexMeasureEqPred114 : Prop := ConvexMeasureStruct54 → ConvexMeasureStruct50 → ConvexMeasureStruct104 → ConvexMeasureStruct136 → CardAbsStruct2 → ConvexMeasureStruct126

end Arithmetic2.E.ConstantFamily
