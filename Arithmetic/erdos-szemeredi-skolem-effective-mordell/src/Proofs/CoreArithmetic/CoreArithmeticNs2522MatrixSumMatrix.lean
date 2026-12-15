import Proofs.AbelianHeights.CoreArithmeticNs2522CoreArithmeticNs1806

namespace CoreArithmeticNs2522

open NumberField Height Matrix Module SchemesCurvesGaloisNs4

variable {g : ℕ}

noncomputable def matrixSumMatrixDef_10 (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def AbelianHeightsNs294 (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ (L : AlgClosureLoc10) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), matrixSumMatrixDef_10 Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

def IsMatrixExistsPred240 (R : List (List ℤ)) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ c c', ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧
  l.foldr (fun (a : ℤ) s => a + matrixSumMatrixDef_10 Ω c / matrixSumMatrixDef_10 Ω c' * s) 0 = 0

def IsDiscrFinrankComputableExistsPred (P : ℕ → ℕ → Prop) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ ArtinGaloisNs1088 A σ),
    P (dim A) (finrank ℚ K) → finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), n < E.p → ArtinGaloisNs3078 A w) → SchemesCurvesStruct78 (U := U) t u →
    ∃ (Ω : Matrix (Fin (8 * dim A)) (Fin (8 * dim A)) ℂ) (N : Matrix _ (Fin (dim A)) ℂ) (Q : Matrix _ _ ℂ),
      CoreArithmeticNs1168.K.MatrixLinearNs1282 Ω ∧ (∀ z, u (Q *ᵥ N *ᵥ z) = u z) ∧
      (∀ m : _ ⊕ Fin (8 * dim A) → ℤ, u (Q *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ z, u z = 0 ↔ ∃ m : _ ⊕ Fin (8 * dim A) → ℤ, N *ᵥ z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      AbelianHeightsNs294 (H n) Ω ∧ IsMatrixExistsPred240 (R n) Ω

def IsDiscrFinrankMatrixExistsPred2 : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ ArtinGaloisNs1088 A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ), finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), n < E.p → ArtinGaloisNs3078 A w) → SchemesCurvesStruct78 (U := U) t u → CoreArithmeticNs1168.K.MatrixLinearNs1282 Ω → N.det ≠ 0 →
    (∀ z, u (N *ᵥ z) = 0 → ∃ m : _ ⊕ Fin (dim A) → ℤ, z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim A) → ℤ, n.factorial • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    AbelianHeightsNs294 (H n) Ω ∧ IsMatrixExistsPred240 (R n) Ω

def IsComputableLePred2 : Prop :=
  (IsAbelianHeightsExistsPred254 → ∀ g d, IsDiscrFinrankComputableExistsPred fun g' d' => g' = g ∧ d' ≤ d) ∧ (IsComputableExistsPred90 → IsDiscrFinrankComputableExistsPred fun _ _ => True) ∧
    ∀ M C, IsComputableExistsPred118 → Computable M → Computable₂ C → IsWittSubspaceNeZeroPred26 M C → IsDiscrFinrankMatrixExistsPred2

end CoreArithmeticNs2522
