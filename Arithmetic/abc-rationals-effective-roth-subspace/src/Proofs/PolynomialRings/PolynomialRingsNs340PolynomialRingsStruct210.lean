import Proofs.PolynomialRings.EConstantH

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open MvPolynomial

abbrev PolynomialRingsStruct210 (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)

abbrev PolynomialRingsStruct410 (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def polynomialRingsDef_282 : PolynomialRingsStruct210 ι φ s := Sum.inr (Sum.inl ())

def mvpolyPolyDef_1218 (j : Fin s) (f : φ) (a : Fin 4) : PolynomialRingsStruct210 ι φ s :=
  Sum.inr (Sum.inr ((j, f), a))

def polynomialRingsDef_386 (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2

def polynomialRingsDef_998 (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)

def polynomialRingsDef_1110 (k : ℕ) : ℕ := 1000 * k ^ 8

def polynomialRingsDef_464 (k : ℕ) : ℕ := 4 * k

def mvpolyPolyDef_696 (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(polynomialRingsDef_386 n k : ℝ) * τ l⌉₊

def mvpolyPolySuppDef_94 (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a

def mvpolyPolyDef_10 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (PolynomialRingsStruct210 ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a +
    Finsupp.single (polynomialRingsDef_282 : PolynomialRingsStruct210 ι φ s) (E - Finsupp.weight w a)) (U.coeff a)

def mvpolyPolyAbsDef_38 (n k : ℕ) : ℝ := (1 / (polynomialRingsDef_386 n k : ℝ) + polynomialRingsDef_998 k) / polynomialRingsDef_464 k

def mvpolyPolyDef_734 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : PolynomialRingsStruct210 ι φ s → ℝ
  | Sum.inl l => mvpolyPolyDef_696 n k τ l * mvpolyPolyAbsDef_38 n k
  | Sum.inr (Sum.inl _) => mvpolyPolyAbsDef_38 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (polynomialRingsDef_464 k : ℝ)),
      mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (u j f) * mvpolyPolyAbsDef_38 n k,
      (1 / 4 + polynomialRingsDef_998 k) / polynomialRingsDef_464 k,
      (1 / (polynomialRingsDef_386 n k : ℝ) + 2 * polynomialRingsDef_998 k) / polynomialRingsDef_464 k] : Fin 4 → ℝ) a

def polynomialRingsDef_254 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / polynomialRingsDef_464 k

def IsMvpolyPolyLtPred26 (s : ℕ) (j : ℕ) (f : φ) : PolynomialRingsStruct210 ι φ s :=
  if h : j < s then mvpolyPolyDef_1218 ⟨j, h⟩ f 0 else polynomialRingsDef_282

def prodMvpolyPolyDef [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ :=
  M * ∏ j : Fin s, ∏ f, eval z (u j f)

def mvpolyPolyLogDef (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((polynomialRingsDef_386 n k : ℝ) * Real.log q)⌉₊

def polynomialRingsDef_986 (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ :=
  Nat.log q (eval z (u j f)).toNat

def absMvpolyPolyDef_6 (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    PolynomialRingsStruct210 ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ polynomialRingsDef_986 q z u j f,
      ((q : ℤ) ^ mvpolyPolyLogDef n k q J * (q : ℤ) ^ (polynomialRingsDef_986 q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ mvpolyPolyLogDef n k q J * (q : ℤ) ^ (polynomialRingsDef_986 q z u j f + 1) -
        ((q : ℤ) ^ mvpolyPolyLogDef n k q J * (q : ℤ) ^ (polynomialRingsDef_986 q z u j f + 1)) %
          eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a

def mvpolyPolyDef_1046 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    PolynomialRingsStruct210 ι φ s → ℕ
  | Sum.inl l => mvpolyPolyLogDef n k q J * mvpolyPolyDef_696 n k τ l
  | Sum.inr (Sum.inl _) => mvpolyPolyLogDef n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![polynomialRingsDef_986 q z u j f,
      mvpolyPolyLogDef n k q J * mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (u j f),
      polynomialRingsDef_986 q z u j f + 1, mvpolyPolyLogDef n k q J + 1] : Fin 4 → ℕ) a

def mvpolyPolyAbsDef_20 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) : PolynomialRingsStruct410 κ φ s → MvPolynomial (PolynomialRingsStruct210 ι φ s) ℤ
  | Sum.inl i => mvpolyPolyDef_10 (mvpolyPolyDef_696 n k τ) (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) =>
    (![mvpolyPolyDef_10 (mvpolyPolyDef_696 n k τ) (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (u j f)) (u j f) -
        X (mvpolyPolyDef_1218 j f 0) * X (mvpolyPolyDef_1218 j f 1),
      X (mvpolyPolyDef_1218 j f 2) * X polynomialRingsDef_282 + X (mvpolyPolyDef_1218 j f 3) * X (mvpolyPolyDef_1218 j f 0) - 1] :
      Fin 2 → MvPolynomial (PolynomialRingsStruct210 ι φ s) ℤ) a

end

end ExplicitBounds.PolynomialRingsNs340
