import Proofs.PolynomialRings.EAuxiliaryConstant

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
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι φ s) (E - Finsupp.weight w a))
    (U.coeff a)
def absDef_50 (n k : ℕ) : ℝ := (1 / (polynomialRingsDef_772 n k : ℝ) + polynomialRingsDef_600 k) / polynomialRingsDef_1130 k
def mvpolyPolyDef_390 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : PolynomialRingsStruct44 ι φ s → ℝ
  | Sum.inl l => ackermannBound n k τ l * absDef_50 n k
  | Sum.inr (Sum.inl _) => absDef_50 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (polynomialRingsDef_1130 k : ℝ)), mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f) * absDef_50 n k,
      (1 / 4 + polynomialRingsDef_600 k) / polynomialRingsDef_1130 k, (1 / (polynomialRingsDef_772 n k : ℝ) + 2 * polynomialRingsDef_600 k) / polynomialRingsDef_1130 k] : Fin 4 → ℝ) a
def polynomialRingsDef_592 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / polynomialRingsDef_1130 k
def IsMvpolyPolyLtPred4 (s : ℕ) (j : ℕ) (f : φ) : PolynomialRingsStruct44 ι φ s := if h : j < s then polynomialRingsDef_220 ⟨j, h⟩ f 0 else coreArithmeticDef_1746
def M' [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ := M * ∏ j : Fin s, ∏ f, eval z (u j f)

def mvpolyPolyLogDef_4 (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((polynomialRingsDef_772 n k : ℝ) * Real.log q)⌉₊
def mvpolyPolyAbsDef_78 (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ := Nat.log q (eval z (u j f)).toNat
def y' (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : PolynomialRingsStruct44 ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ mvpolyPolyAbsDef_78 q z u j f,
      ((q : ℤ) ^ mvpolyPolyLogDef_4 n k q J * (q : ℤ) ^ (mvpolyPolyAbsDef_78 q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ mvpolyPolyLogDef_4 n k q J * (q : ℤ) ^ (mvpolyPolyAbsDef_78 q z u j f + 1) -
        ((q : ℤ) ^ mvpolyPolyLogDef_4 n k q J * (q : ℤ) ^ (mvpolyPolyAbsDef_78 q z u j f + 1)) % eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a
def e' (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : PolynomialRingsStruct44 ι φ s → ℕ
  | Sum.inl l => mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ l
  | Sum.inr (Sum.inl _) => mvpolyPolyLogDef_4 n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![mvpolyPolyAbsDef_78 q z u j f, mvpolyPolyLogDef_4 n k q J * mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f), mvpolyPolyAbsDef_78 q z u j f + 1,
      mvpolyPolyLogDef_4 n k q J + 1] : Fin 4 → ℕ) a
def mvpolyPolyAbsDef_80 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    PolynomialRingsStruct392 κ φ s → MvPolynomial (PolynomialRingsStruct44 ι φ s) ℤ
  | Sum.inl i => hom (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f)) (u j f) - X (polynomialRingsDef_220 j f 0) * X (polynomialRingsDef_220 j f 1),
      X (polynomialRingsDef_220 j f 2) * X coreArithmeticDef_1746 + X (polynomialRingsDef_220 j f 3) * X (polynomialRingsDef_220 j f 0) - 1] : Fin 2 → MvPolynomial (PolynomialRingsStruct44 ι φ s) ℤ) a
end

end Arithmetic2.E.WittSubspaceNs908
