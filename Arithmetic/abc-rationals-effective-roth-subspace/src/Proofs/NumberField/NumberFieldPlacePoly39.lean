import Proofs.NumberField.NumberFieldFinrankPrime5
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

section

noncomputable section
namespace aux_sym_4781.AuxNs2405
open NumberField Module Filter Polynomial

def finsetSumDef_27 {n : ℕ} {F : Type} [Field F] (π : Fin n → Fin n) (y : Fin n → F) : Prop :=
  ∀ a, ∑ b ∈ Finset.univ.filter fun b => π b = a, y b = 0

def polyPrimeComplexDef (m : ℕ) (x : ℂ) : Prop := ∀ (R : ℚ[X]) (q k : ℕ), q.Prime → ¬ q ∣ m →
  IsIntegral ℤ (aeval x R ^ (k + 1) / q) → IsIntegral ℤ (aeval x R / q)

structure aux_decl_161 {n : ℕ} (m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) → ℂ) : Prop where
  integral : IsIntegral ℤ (z 0)
  conjugate : ∀ x : ℂ, aeval x (minpoly ℚ (z 0)) = 0 ↔ ∃ b, z b = x
  fibre : finsetSumDef_27 π z
  ne : z 0 ≠ 0
  least : ∀ R : ℚ[X], IsIntegral ℤ (aeval (z 0) R) → (finsetSumDef_27 π fun b => aeval (z b) R) →
    ‖fun b => aeval (z b) R‖ < ‖z‖ → aeval (z 0) R = 0
  radical : polyPrimeComplexDef m (z 0)

def numberFieldPlacePolyDef_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (m q : ℕ)
  (x : F) (R : ℚ[X]), polyPrimeComplexDef m (τ x) → q.Prime → ¬ q ∣ m →
    (∀ w : FinitePlace F, w (q : F) < 1 → w (q * aeval x R) < 1) → ∀ w : FinitePlace F,
        w (q : F) < 1 → w (aeval x R) ≤ 1

def numberFieldRingHomPrimeDef_2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ) (x : K),
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → polyPrimeComplexDef m (σ x)

end aux_sym_4781.AuxNs2405
