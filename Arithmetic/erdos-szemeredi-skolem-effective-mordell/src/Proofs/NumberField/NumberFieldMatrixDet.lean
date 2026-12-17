import Proofs.NumberField.NumberFieldMatrixDet7

namespace AuxNs4304

open NumberField Height Matrix Module SchemeGaloisNs

variable {g : ℕ}

noncomputable def aux_sym_3115 (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def AuxNs3430 (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ (L : AuxStruct297) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), aux_sym_3115 Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

def matrixComplexListDef (R : List (List ℤ)) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ c c', ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧
  l.foldr (fun (a : ℤ) s => a + aux_sym_3115 Ω c / aux_sym_3115 Ω c' * s) 0 = 0

def numberFieldMatrixFinrankDef_4 (P : ℕ → ℕ → Prop) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ aux_sym_3628 A σ),
    P (dim A) (finrank ℚ K) → finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : AuxNs5604 K) (E : AuxNs79 w), n < E.p → AuxNs6688 A w) → RingHomComplexDerivStruct (U := U) t u →
    ∃ (Ω : Matrix (Fin (8 * dim A)) (Fin (8 * dim A)) ℂ) (N : Matrix _ (Fin (dim A)) ℂ) (Q : Matrix _ _ ℂ),
      AuxNs2092.K.aux_sym_4990 Ω ∧ (∀ z, u (Q *ᵥ N *ᵥ z) = u z) ∧
      (∀ m : _ ⊕ Fin (8 * dim A) → ℤ, u (Q *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ z, u z = 0 ↔ ∃ m : _ ⊕ Fin (8 * dim A) → ℤ, N *ᵥ z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      AuxNs3430 (H n) Ω ∧ matrixComplexListDef (R n) Ω

def numberFieldMatrixDetDef_11 : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ aux_sym_3628 A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ), finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : AuxNs5604 K) (E : AuxNs79 w), n < E.p → AuxNs6688 A w) → RingHomComplexDerivStruct (U := U) t u → AuxNs2092.K.aux_sym_4990 Ω → N.det ≠ 0 →
    (∀ z, u (N *ᵥ z) = 0 → ∃ m : _ ⊕ Fin (dim A) → ℤ, z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim A) → ℤ, n.factorial • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    AuxNs3430 (H n) Ω ∧ matrixComplexListDef (R n) Ω

def computableDef_17 : Prop :=
  (auxDef_11397 → ∀ g d, numberFieldMatrixFinrankDef_4 fun g' d' => g' = g ∧ d' ≤ d) ∧ (computableDef_74 → numberFieldMatrixFinrankDef_4 fun _ _ => True) ∧
    ∀ M C, computableDef_99 → Computable M → Computable₂ C → auxDef_7746 M C → numberFieldMatrixDetDef_11

end AuxNs4304
