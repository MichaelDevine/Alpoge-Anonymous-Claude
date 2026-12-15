import Mathlib

section

namespace ExplicitBounds.MatrixLinearNs2526

section Defs

variable {K : Type} [Field K] [CharZero K]

def IsPolynomialRingsMemPred (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x ∈ κ

def IsPolynomialRingsEqZeroPred8 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x = 0

noncomputable def matrixDetDef_90 {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : K :=
  (Matrix.of fun i j => d j (u i) / u i).det

def TorusFourierNs6 (κ : IntermediateField ℚ K) {ι : Type} [DecidableEq ι] (D : ι → Derivation ℚ K K)
    (T : ι → K) : Prop :=
  (∀ i, IsPolynomialRingsEqZeroPred8 κ (D i)) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0

end Defs

end ExplicitBounds.MatrixLinearNs2526

namespace Arithmetic2.V.MatrixLinearNs2526

open ExplicitBounds.MatrixLinearNs2526

def PolynomialRingsStruct130 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
  (ι : Type) [DecidableEq ι] (T : ι → K), IsTranscendenceBasis κ T →
    ∃ D : ι → Derivation ℚ K K, TorusFourierNs6 κ D T

def PolynomialRingsStruct226 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
  (L : Type) [Field L] [CharZero L] [Algebra K L] (ι : Type) (T : ι → K), IsTranscendenceBasis κ T →
    ∀ d : Derivation ℚ K L, (∀ x ∈ κ, d x = 0) → (∀ i, d (T i) = 0) → d = 0

def MvpolyPolyPrimeStruct40 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T →
  ∀ ρ : K, ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ →
  ∃ (q : MvPolynomial (Fin s) κ) (v : Valuation K (WithZero (Multiplicative ℤ)))
    (R B : Subalgebra ℚ K) (e : Finset K),
    Prime q ∧ 1 < v ρ ∧ v (MvPolynomial.aeval T q) < 1 ∧
    (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧
      x * MvPolynomial.aeval T b = MvPolynomial.aeval T a) ∧
    (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧
    (∀ b ∈ B, v b ≤ 1) ∧ ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a

end Arithmetic2.V.MatrixLinearNs2526

namespace ExplicitBounds.MatrixLinearNs2526

def SubmoduleStruct4 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (c s : ℕ) (δ : Fin c → Derivation ℚ K K)
  (D : Fin s → Derivation ℚ K K), (∀ a, IsPolynomialRingsMemPred κ (δ a)) →
  (∀ E, IsPolynomialRingsEqZeroPred8 κ E → E ∈ Submodule.span K (Set.range D)) →
  ∀ (ξ : Fin c ⊕ Fin s → K) (B₀ : Fin s → Fin c ⊕ Fin s), matrixDetDef_90 D (ξ ∘ B₀) ≠ 0 →
  IsIntegral (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      matrixDetDef_90 D (ξ ∘ B) / matrixDetDef_90 D (ξ ∘ B₀)))
    (matrixDetDef_90 (Sum.elim δ D) ξ / matrixDetDef_90 D (ξ ∘ B₀))

def PolynomialRingsStruct286 : Prop := ∀ (K : Type) [Field K] [CharZero K] (c s : ℕ)
  (δ : Fin c → Derivation ℚ K K) (D : Fin s → Derivation ℚ K K) (ξ : Fin c ⊕ Fin s → K),
  matrixDetDef_90 (Sum.elim δ D) ξ ≠ 0 → ∃ B₀ : Fin s → Fin c ⊕ Fin s, matrixDetDef_90 D (ξ ∘ B₀) ≠ 0

end ExplicitBounds.MatrixLinearNs2526

end
