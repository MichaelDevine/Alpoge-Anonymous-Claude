import Proofs.WittSubspace.AllDegreesFormCalculusWittSubspaceNs46
import Proofs.WittSubspace.WittSubspaceNs908SubmoduleAbsLe

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

section
variable {ι κ : Type} {s : ℕ}

def mvpolyPolyDef_1040 (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def polynomialRingsDef_928 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : PolynomialRingsStruct44 ι Unit s → ℝ := mvpolyPolyDef_390 n k τ (mvpolyPolyDef_1040 u)

def mvpolyPolyDef_1218 (s : ℕ) (j : ℕ) : PolynomialRingsStruct44 ι Unit s := IsMvpolyPolyLtPred4 s j ()

def mvpolyPolySuppDef_24 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) : MvPolynomial (PolynomialRingsStruct44 ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι Unit s) (E - Finsupp.weight w a))
    (U.coeff a)

def relativeLogHeight {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) :
    PolynomialRingsStruct392 κ Unit s → MvPolynomial (PolynomialRingsStruct44 ι Unit s) R
  | Sum.inl i => mvpolyPolySuppDef_24 (ackermannBound n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (polynomialRingsDef_220 j f 0) * X (polynomialRingsDef_220 j f 1),
      X (polynomialRingsDef_220 j f 2) * X coreArithmeticDef_1746 + X (polynomialRingsDef_220 j f 3) * X (polynomialRingsDef_220 j f 0) - 1] : Fin 2 → MvPolynomial (PolynomialRingsStruct44 ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def polynomialRingsDef_1234 (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def absProdDef_2 (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def absAbsDef_16 (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : PolynomialRingsStruct44 ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ polynomialRingsDef_1234 q (z (u j)),
      (q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + polynomialRingsDef_1234 q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def mvpolyPolyDef_1270 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : PolynomialRingsStruct44 ι Unit s → ℕ
  | Sum.inl l => mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ l
  | Sum.inr (Sum.inl _) => mvpolyPolyLogDef_4 n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![polynomialRingsDef_1234 q (z (u j)), mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ (u j), polynomialRingsDef_1234 q (z (u j)) + 1,
      mvpolyPolyLogDef_4 n k q J + 1] : Fin 4 → ℕ) a

def suppMvpolyPolyDef (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (ackermannBound n k τ) a
end Field

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
