import Proofs.MatrixLinear.ParshinCoreArithmeticNs2644

namespace Arithmetic2.Parshin.CombinatoricsGraphNs

open Module

def CoreArithmeticNs186 (p : ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N],
    CoreArithmeticNs2644 K W N → Prop) : Prop := ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N]
  [Module ℚ N] (Z : CoreArithmeticNs2644 K W N), Z.CoreArithmeticNs134 → p K W N Z

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N] (Z : CoreArithmeticNs2644 K W N)

def matrix_linear_le_lem_12 (s : ℝ) (A A' : Submodule K W) : ℝ := Z.B Z.H (Z.c A' - Z.c A) + s * Z.B Z.f (Z.c A' - Z.c A)

noncomputable def matrix_linear_eq_lem_10600 (A A' : Submodule K W) : ℝ :=
  artinGaloisDef_56 A A' * (Z.ch A' - Z.ch A) - Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)

def q (D : N) : ℝ := Z.B Z.H D ^ 2 - Z.B Z.H Z.H * Z.B D D

def WittSubspaceNs16 : Prop := CoreArithmeticNs186 fun _ _ N _ _ _ _ _ Z => 0 < Z.B Z.f Z.H ∧
  (∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2) ∧
  (∀ P D, 0 < Z.B P P → 0 < Z.B Z.f P → 0 < Z.B D D → 0 ≤ Z.B P D → 0 < Z.B Z.f D) ∧
  ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ), (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2

def IsAbsSumEventuallyPred : Prop := CoreArithmeticNs186 fun _ _ _ _ _ _ _ _ Z => ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' →
  artinGaloisDef_56 A A' ≤ r → (∀ A'', A ≤ A'' → A'' ≤ A' → artinGaloisDef_56 A A' * matrix_linear_le_lem_12 Z s A A'' ≤ artinGaloisDef_56 A A'' * matrix_linear_le_lem_12 Z s A A' + δ) →
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * matrix_linear_eq_lem_10600 Z A A' ≤ C * δ ^ 2

def WittSubspaceNs1036 : Prop := CoreArithmeticNs186 fun _ _ _ _ _ _ _ _ Z => ∀ A, A ≠ ⊤ → ∀ η : ℝ, 0 < η → ∃ (A₁ : Submodule _ _) (μ : ℝ), A < A₁ ∧
  matrix_linear_le_lem_12 Z 0 A A₁ = μ * artinGaloisDef_56 A A₁ ∧ -η ≤ μ ∧ (∀ A'', A ≤ A'' → matrix_linear_le_lem_12 Z 0 A A'' ≤ (μ + η) * artinGaloisDef_56 A A'') ∧
  (∀ A'', A₁ ≤ A'' → matrix_linear_le_lem_12 Z 0 A₁ A'' ≤ (μ + η) * artinGaloisDef_56 A₁ A'') ∧ Z.B Z.H Z.H * matrix_linear_eq_lem_10600 Z A A₁ ≤ η

def WittSubspaceWeightsNs : Prop := CoreArithmeticNs186 fun _ _ _ _ _ _ _ _ Z => ∀ (A : Submodule _ _) (a : ℝ),
  (∀ A'', A ≤ A'' → matrix_linear_le_lem_12 Z 0 A A'' ≤ a * artinGaloisDef_56 A A'') → Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * matrix_linear_le_lem_12 Z 0 A ⊤

def CoreArithmeticNs48 : Prop := CoreArithmeticNs186 fun K W _ _ _ _ _ _ Z => ∀ (Q : Submodule K W) (a : ℝ), finrank K Q = 2 → ∃ C : ℝ, 0 < C ∧
  ∀ X, 0 ≤ Z.B X X → |Z.B Z.H X| ≤ a → ∀ m : ℕ, 0 < m → ∀ l : Fin m → Submodule K W,
    (∀ i, l i ≤ Q ∧ finrank K (l i) = 1) → ∀ E, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X → Z.EffectiveForm E →
      -C ≤ Z.B E E ∧ Z.B Z.H E ≤ C

def Plane : Prop := CoreArithmeticNs186 fun K W _ _ _ _ _ _ Z => ∀ Q : Submodule K W, finrank K Q = 2 → 0 < Z.B (Z.c Q) (Z.c Q) →
  0 ≤ Z.B Z.H (Z.c Q) → 3 * Z.ch Q ≤ Z.B (Z.c Q) (Z.c Q)

def MatrixLinearNs550 : Prop := WittSubspaceNs16
def IsMatrixLinearEqPred134 : Prop := WittSubspaceNs16 → IsAbsSumEventuallyPred
def IsWittSubspaceLtPred18 : Prop := IsAbsSumEventuallyPred → WittSubspaceNs1036
def PolynomialRingsNs1688 : Prop := WittSubspaceNs16 → WittSubspaceNs1036 → WittSubspaceWeightsNs
def IsMatrixLinearEqPred1892 : Prop := WittSubspaceNs16 → CoreArithmeticNs48
def IsMatrixLinearEqPred710 : Prop := WittSubspaceNs16 → CoreArithmeticNs48 → Plane
def WittSubspaceNs1038 : Prop := WittSubspaceNs16 → WittSubspaceNs1036 → WittSubspaceWeightsNs → Plane → MatrixLinearStruct324

end Arithmetic2.Parshin.CombinatoricsGraphNs
