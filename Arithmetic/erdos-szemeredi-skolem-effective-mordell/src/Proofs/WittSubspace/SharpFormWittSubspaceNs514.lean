module
public import Proofs.WittSubspace.OneIdealNormIdeal
public import Proofs.MatrixLinear.MatrixLinearNs12PolynomialRingsEq
public import Proofs.WittSubspace.EffectiveFormTangent2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.One Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

section
variable {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]

def WittSubspaceNs514 (w : Option Nat.Primes) (ε : ℝ) (x u : ι → ℚ) : Prop :=
  w.elim (∀ l, padicNormAbsPrimeDef none (u l / x l) ≤ ε) fun q => IsIdealNormIdealMatrixExistsPred q x u

def MatrixLinearAlgebraNs2 (x : ι → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (G : ℝ) : Prop :=
  ∃ o : Option Nat.Primes → ℝ, (Function.support o).Finite ∧ G ≤ ∑ᶠ w, o w ∧ ∀ w (C' : Matrix β κ ℚ) (C : Matrix β β ℚ),
    (∀ a, WittSubspaceNs514 w 1 x ((C' * V + C * U) a)) → padicNormAbsPrimeDef w C.det ≤ Real.exp (-o w)

def CombinatoricsGraphNs1036 (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) (θ : κ → ℚ) : Prop :=
  ∀ w c, WittSubspaceNs514 w 1 x (c ᵥ* V) → padicNormAbsPrimeDef w (c ⬝ᵥ θ) ≤ w.elim ε fun _ => 1

def IsMatrixMatrixExistsPred (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop := ∃ θ, θ ≠ 0 ∧ CombinatoricsGraphNs1036 x V ε θ

def MatrixLinearNs1890 (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop :=
  ∃ e : Matrix κ κ ℚ, e.det ≠ 0 ∧ ∀ w i, WittSubspaceNs514 w ε x ((e * V) i)

def abelianHeightsDef_496 {F : Type} [Field F] (x : ι → F) (V : Matrix κ ι F) (I : κ → ι) : Matrix κ κ F :=
  Matrix.of fun a b => V a (I b) / x (I b)
end

def matrixDef_270 (ι : Type) : Matrix Empty ι ℚ := 0

def WittSubspaceNormsNs4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → ℚ), (∀ l, x l ≠ 0) →
  (∃ M : Option Nat.Primes → Matrix ι ι ℚ, (Set.range M).Finite ∧ ∀ w, (M w).det ≠ 0 ∧
    ∀ u, WittSubspaceNs514 w 1 x u ↔ ∀ l, padicNormAbsPrimeDef w ((u ᵥ* M w) l) ≤ 1) ∧
  ∀ w ε u, (WittSubspaceNs514 w ε x u → ∀ l, (padicNormAbsPrimeDef w (x l) ≤ 1 → padicNormAbsPrimeDef w (u l) ≤ w.elim ε fun _ => 1) ∧
      padicNormAbsPrimeDef w (u l / x l) ≤ w.elim ε fun q => ((q : ℕ) : ℝ)) ∧
    ((∀ l, padicNormAbsPrimeDef w (u l / x l) ≤ 1) → WittSubspaceNs514 w 1 x u)

def ValStruct28 : Prop := ∀ (F ι κ : Type) [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ)
  (x : ι → F) (V : Matrix κ ι F), (∀ l, x l ≠ 0) → LinearIndependent F V.row →
    ∃ I, (abelianHeightsDef_496 x V I).det ≠ 0 ∧ ∀ a l, w (((abelianHeightsDef_496 x V I)⁻¹ * V) a l / x l) ≤ 1

def IsMatrixDetNeZeroPred6 : Prop := (∀ (ι ι' κ κ' β β' : Type) [Fintype κ] [Fintype κ'] [Fintype β] [Fintype β'] [DecidableEq β]
    [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ)
    (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ) (R : Matrix β' β' ℚ) (e : β' ≃ β) (G G' : ℝ), G' ≤ G →
    V'.submatrix id j = P * V → U'.submatrix id j = Q * V + R * U.submatrix e id → R.det ≠ 0 →
      MatrixLinearAlgebraNs2 (x' ∘ j) V U G → MatrixLinearAlgebraNs2 x' V' U' G') ∧
  ∀ (ι κ : Type) [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ),
    (MatrixLinearAlgebraNs2 x V (matrixDef_270 ι) G ↔ G ≤ 0) ∧ (MatrixLinearAlgebraNs2 x (matrixDef_270 ι) V G → IsInfPlaceFinPlaceFinrankExistsPred4 x V G)

def CoreArithmeticNs1122 : Prop := ∀ (ι κ μ β : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
  (x : ι → ℚ) (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ) (G G' : ℝ), (∀ l, x l ≠ 0) →
  LinearIndependent ℚ (fromRows (fromRows V W) U).row → MatrixLinearAlgebraNs2 x (fromRows V W) U G → MatrixLinearAlgebraNs2 x V W G' →
    MatrixLinearAlgebraNs2 x V (fromRows W U) (G + G' - 4 * (card κ + card μ + card β + 1 : ℕ) ^ 2)

def MatrixDetExpStruct2 : Prop := ∀ (ι κ β : Type) [Fintype κ] [Fintype β] [DecidableEq β] (x : ι → ℚ) (V : Matrix κ ι ℚ)
  (U : Matrix β ι ℚ) (B : Matrix β β ℚ) (b : Option Nat.Primes → ℝ), B.det ≠ 0 → (Function.support b).Finite →
  (∀ w c c' y y', WittSubspaceNs514 w 1 x (c ᵥ* V + y ᵥ* U) → WittSubspaceNs514 w 1 x (c' ᵥ* V + y' ᵥ* U) →
    padicNormAbsPrimeDef w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (b w)) → MatrixLinearAlgebraNs2 x V U (-(card β / 2 * ∑ᶠ w, b w) - card β ^ 2)

def TensorLiouvilleLocalNs : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ),
  (∀ l, x l ≠ 0) → LinearIndependent ℚ V.row → 0 < ε → IsMatrixMatrixExistsPred x V ε ∨ MatrixLinearNs1890 x V (12 ^ card κ / ε)

def LogHeightMatrixDetStruct : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ)
  (G Λ : ℝ), (∀ l, x l ≠ 0) → 0 ≤ Λ → CombinatoricsGraphNs1036 x V (Real.exp Λ) θ → ¬ MatrixLinearAlgebraNs2 x (matrixDef_270 ι) V G → ∀ I,
  (abelianHeightsDef_496 x V I).det ≠ 0 → logHeight ((abelianHeightsDef_496 x V I)⁻¹ *ᵥ θ) ≤ G + 2 * ∑ l, logHeight₁ (x l) + Λ + card κ ^ 2

def LogHeightPadicValLogStruct : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℚ) (R : ℕ), ∃ S : Finset Nat.Primes,
  (∀ q ∉ S, ∀ l, |padicValRat q (x l)| ≤ R) ∧ R * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * ∑ l, logHeight₁ (x l)

def WittSubspaceNs350 : Prop := MatrixLinearNs12.WittSubspaceNs188 → IsMatrixDetNeZeroPred6
def MatrixLinearNs676 : Prop := MatrixLinearNs12.WittSubspaceNs188 → WittSubspaceNormsNs4 → CoreArithmeticNs1122
def MatrixLinearNs1808 : Prop := MatrixLinearNs12.WittSubspaceNs188 → MatrixDetExpStruct2
def WittSubspaceNs1152 : Prop := MatrixLinearNs12.WittSubspaceNs188 → PadicNormMatrixDetStruct → WittSubspaceNormsNs4 → ValStruct28 → TensorLiouvilleLocalNs
def WittSubspaceNs390 : Prop := MatrixLinearNs12.WittSubspaceNs188 → WittSubspaceNormsNs4 → LogHeightMatrixDetStruct

end Arithmetic2.V.SharpForm
