import Proofs.PolynomialRings.EConstantM

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville MvPolynomial

abbrev PolynomialRingsStruct44 (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
abbrev PolynomialRingsStruct392 (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def coreArithmeticDef_1746 : PolynomialRingsStruct44 ι φ s := Sum.inr (Sum.inl ())
def polynomialRingsDef_220 (j : Fin s) (f : φ) (a : Fin 4) : PolynomialRingsStruct44 ι φ s := Sum.inr (Sum.inr ((j, f), a))

def polynomialRingsDef_772 (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2
def polynomialRingsDef_600 (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)
def polynomialRingsDef_150 (k : ℕ) : ℕ := 1000 * k ^ 8
def polynomialRingsDef_1130 (k : ℕ) : ℕ := 4 * k
def ackermannBound (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(polynomialRingsDef_772 n k : ℝ) * τ l⌉₊
def mvpolyPolySuppDef_14 (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a
def hom (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (PolynomialRingsStruct44 ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι φ s)
      (E - Finsupp.weight w a))
    (U.coeff a)
def absDef_50 (n k : ℕ) : ℝ := (1 / (polynomialRingsDef_772 n k : ℝ) + polynomialRingsDef_600 k) / polynomialRingsDef_1130 k
def mvpolyPolyDef_390 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : PolynomialRingsStruct44 ι φ s → ℝ
  | Sum.inl l => ackermannBound n k τ l * absDef_50 n k
  | Sum.inr (Sum.inl _) => absDef_50 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (polynomialRingsDef_1130 k : ℝ)), mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) * absDef_50 n k,
      (1 / 4 + polynomialRingsDef_600 k) / polynomialRingsDef_1130 k, (1 / (polynomialRingsDef_772 n k : ℝ) + 2 * polynomialRingsDef_600 k) / polynomialRingsDef_1130 k] : Fin 4 → ℝ) a
def polynomialRingsDef_592 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / polynomialRingsDef_1130 k
def IsMvpolyPolyLtPred4 (s : ℕ) (j : ℕ) (f : φ) : PolynomialRingsStruct44 ι φ s := if h : j < s then polynomialRingsDef_220 ⟨j, h⟩ f 0 else coreArithmeticDef_1746

def mvpolyPolyLogDef_4 (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((polynomialRingsDef_772 n k : ℝ) * Real.log q)⌉₊
def mvpolyPolyAbsDef_80 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    PolynomialRingsStruct392 κ φ s → MvPolynomial (PolynomialRingsStruct44 ι φ s) ℤ
  | Sum.inl i => hom (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f)) (u j f) - X (polynomialRingsDef_220 j f 0) * X
                             (polynomialRingsDef_220 j f 1),
      X (polynomialRingsDef_220 j f 2) * X coreArithmeticDef_1746 + X (polynomialRingsDef_220 j f 3) * X (polynomialRingsDef_220 j f 0) - 1] : Fin 2 → MvPolynomial (PolynomialRingsStruct44 ι φ s) ℤ) a
end

end Arithmetic2.E.WittSubspaceNs908

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville MvPolynomial

def CardStruct148 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (PolynomialRingsStruct44 ι φ s) ≤ polynomialRingsDef_150 k ∧ Fintype.card (PolynomialRingsStruct392 κ φ s) ≤ polynomialRingsDef_150 k ∧ Fintype.card φ ≤ polynomialRingsDef_150 k ∧ n ≤
      polynomialRingsDef_150 k ∧ s ≤ polynomialRingsDef_150 k ∧
    k < polynomialRingsDef_150 k ∧ 1 ≤ k

end Arithmetic2.E.WittSubspaceNs908

end

end

namespace Arithmetic2.E.WittSubspaceNs908

theorem core_arithmetic_le_lem_4802 : CardStruct148 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk
  have hk : 1 ≤ k := by omega
  have h_eq_hyp_7938 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  have h_card_le_hyp_416 : s * Fintype.card φ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hsk hφ
  simp only [polynomialRingsDef_150, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

end Arithmetic2.E.WittSubspaceNs908

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville MvPolynomial

namespace PolynomialRingsNs398

theorem polynomial_rings_le_lem_672 (n k : ℕ) : (polynomialRingsDef_772 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [polynomialRingsDef_772]

theorem artin_galois_le_lem_42 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : ackermannBound n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold ackermannBound
  rw [Nat.ceil_le, polynomial_rings_le_lem_672]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

end PolynomialRingsNs398

end Arithmetic2.E.WittSubspaceNs908

end

end
