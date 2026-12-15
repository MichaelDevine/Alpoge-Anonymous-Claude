import Proofs.PolynomialRings.WittSubspaceNs908FieldMvpolyPoly1040

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

def finrankExpDef (F : Type) [Field F] [NumberField F] : ℝ := 2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)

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
    0 ≤ polynomialRingsDef_592 k γ j ∧ polynomialRingsDef_592 k γ j + 1 / (polynomialRingsDef_150 k : ℝ) ≤ g j * (logNorm (z (u j)) / (polynomialRingsDef_1130 k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  absProdDef_2 s z u M ≠ 0 ∧ logNorm (absProdDef_2 s z u M) ≤ polynomialRingsDef_150 k * (polynomialRingsDef_1130 k * J)

def IsInfPlacePrimeCardNeZeroPred : Prop := FinrankLogStruct6 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    artinGaloisDef_10 ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (polynomialRingsDef_1130 k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + polynomialRingsDef_1234 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ finrankExpDef F * w (z (u j) : F)) →
  (∀ l : PolynomialRingsStruct44 ι Unit s, mvpolyPolyDef_1270 n k q J τ z u l * Real.log q ≤ polynomialRingsDef_928 n k τ u l * (polynomialRingsDef_1130 k * J) ∧
    Q' * (logHeightFinrankDef_2 (absAbsDef_16 n k q J z u c l) - mvpolyPolyDef_1270 n k q J τ z u l * Real.log q) ≤ polynomialRingsDef_1130 k * J) ∧
  (polynomialRingsDef_150 k : ℝ) * (Q' + 1) * Real.log q ≤ polynomialRingsDef_1130 k * J

def MvpolyPolyPrimeStruct20 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (IsAbsExistsPred382 Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ IsAbsExistsPred382 → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, IsMvpolyPolySubmoduleLePred6 k IsAbsExistsPred382 J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : PolynomialRingsStruct392 κ Unit s, IsMvpolyPolySubmoduleLePred6 (polynomialRingsDef_150 k) Q' (polynomialRingsDef_1130 k * J) (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i) ∧
    aeval (fun l => (absAbsDef_16 n k q J z u c l : F) / (q : F) ^ mvpolyPolyDef_1270 n k q J τ z u l) (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, absAbsDef_16 n k q J z u c (mvpolyPolyDef_1218 (ι := ι) s j) = z (u j)

def MvpolyPolyTotDegStruct16 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : PolynomialRingsStruct392 κ Unit s, MvPolynomial.map σ (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i) =
      relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (ackermannBound n k τ) a ≤ suppMvpolyPolyDef n k τ ρ i) ∧
    suppMvpolyPolyDef n k τ ρ i ≤ (n + 1) * k ^ 3

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
