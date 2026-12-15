import Proofs.WittSubspace.AllDegreesFormCalculusWittSubspaceNs46Part3
import Proofs.ArtinGalois.WittSubspaceNs908BinomialAbs130
import Proofs.MatrixLinear.AllDegreesFormFieldSubmoduleExistsPred112Part2
import Proofs.PolynomialRings.WittSubspaceNs908PolynomialRingsStruct44Part2

section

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

def mvpolyPolySuppDef_24 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    MvPolynomial (PolynomialRingsStruct44 ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι Unit s)
      (E - Finsupp.weight w a))
    (U.coeff a)

def relativeLogHeight {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R)
    (u : ℕ → ι) :
    PolynomialRingsStruct392 κ Unit s → MvPolynomial (PolynomialRingsStruct44 ι Unit s) R
  | Sum.inl i => mvpolyPolySuppDef_24 (ackermannBound n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (polynomialRingsDef_220 j f 0) * X (polynomialRingsDef_220 j f 1),
      X (polynomialRingsDef_220 j f 2) * X coreArithmeticDef_1746 + X (polynomialRingsDef_220 j f 3) * X (polynomialRingsDef_220 j f 0) - 1] : Fin 2 →
          MvPolynomial (PolynomialRingsStruct44 ι Unit s) R) a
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
  | Sum.inr (Sum.inr ((j, _), a)) => (![polynomialRingsDef_1234 q (z (u j)), mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ (u j),
                                       polynomialRingsDef_1234 q (z (u j)) + 1,
      mvpolyPolyLogDef_4 n k q J + 1] : Fin 4 → ℕ) a

def suppMvpolyPolyDef (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (ackermannBound n k τ) a
end Field

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

def finrankExpDef (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)

def InfPlaceStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ finrankExpDef F * w (u : F)

def PolynomialRingsNs398 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
  (∀ l, 0 ≤ τ l) ∧ (∀ l, 0 ≤ polynomialRingsDef_928 (s := s) n k τ u l ∧ polynomialRingsDef_928 (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, g j ≤ polynomialRingsDef_150 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ absProdDef_2 s z u M ∧ logNorm (z (u j)) ≤ polynomialRingsDef_1130 k * J / 4 ∧
    0 ≤ polynomialRingsDef_592 k γ j ∧ polynomialRingsDef_592 k γ j + 1 / (polynomialRingsDef_150 k : ℝ) ≤ g j * (logNorm (z (u j)) / (polynomialRingsDef_1130 k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  absProdDef_2 s z u M ≠ 0 ∧ logNorm (absProdDef_2 s z u M) ≤ polynomialRingsDef_150 k * (polynomialRingsDef_1130 k * J)

def MvpolyPolyPrimeStruct20 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (IsAbsExistsPred382 Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ IsAbsExistsPred382 → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, IsMvpolyPolySubmoduleLePred6 k IsAbsExistsPred382 J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : PolynomialRingsStruct392 κ Unit s, IsMvpolyPolySubmoduleLePred6 (polynomialRingsDef_150 k) Q' (polynomialRingsDef_1130 k * J) (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i) ∧
    aeval (fun l => (absAbsDef_16 n k q J z u c l : F) / (q : F) ^ mvpolyPolyDef_1270 n k q J τ z u l)
        (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, absAbsDef_16 n k q J z u c (mvpolyPolyDef_1218 (ι := ι) s j) = z (u j)

def MvpolyPolyTotDegStruct16 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : PolynomialRingsStruct392 κ Unit s, MvPolynomial.map σ (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i) =
      relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (ackermannBound n k τ) a ≤ suppMvpolyPolyDef n k τ ρ i) ∧
    suppMvpolyPolyDef n k τ ρ i ≤ (n + 1) * k ^ 3

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

def MvpolyPolyPrimeStruct8 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : WittSubspaceNs46 p) (z' : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p), m * z' coreArithmeticDef_1746 = 1 →
    IsMvpolyPolyPropPred136 p n s (polynomialRingsDef_150 k) z' (relativeLogHeight n k τ E ρ u) (mvpolyPolyDef_1218 s) g (polynomialRingsDef_928 n k τ u) (polynomialRingsDef_592 k γ) →
    IsMvpolyPolyPropPred136 p n s k (fun l => m ^ ackermannBound n k τ l * z' (Sum.inl l)) ρ u g τ γ

def IsPrimeCoprimeEqPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : WittSubspaceNs46 p)

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

theorem witt_subspace_eq_lem_564 (h : InfPlaceStruct2) : InfPlaceStruct4 :=
  fun F _ _ a u hu => h F a u hu

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end
