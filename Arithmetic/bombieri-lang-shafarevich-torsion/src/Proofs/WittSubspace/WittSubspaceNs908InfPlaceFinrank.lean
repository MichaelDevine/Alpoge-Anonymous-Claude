import Proofs.WittSubspace.WittSubspaceNs908FinrankExp

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 polynomialRingsDef_600 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

def InfPlaceFinrankLogStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ logNorm x ∧ logNorm x ≤ logHeightFinrankDef_2 x ∧ logNorm (x * y) ≤ logNorm x + logNorm y

def WittSubspaceStruct126 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (polynomialRingsDef_772 n k : ℝ) * τ l ≤ ackermannBound n k τ l ∧ ackermannBound n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : PolynomialRingsStruct44 ι Unit s, 0 ≤ polynomialRingsDef_928 (s := s) n k τ u l ∧ polynomialRingsDef_928 (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, polynomialRingsDef_928 (s := s) n k τ u (polynomialRingsDef_220 j () 1) = ackermannBound n k τ (u j) * absDef_50 n k

def IsWittSubspaceNeZeroPred46 : Prop := InfPlaceFinrankLogStruct4 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
  (∀ j < s, g j ≤ polynomialRingsDef_150 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ absProdDef_2 s z u M ∧ logNorm (z (u j)) ≤ polynomialRingsDef_1130 k * J / 4 ∧
    0 ≤ polynomialRingsDef_592 k γ j ∧ polynomialRingsDef_592 k γ j + 1 / (polynomialRingsDef_150 k : ℝ) ≤ g j * (logNorm (z (u j)) / (polynomialRingsDef_1130 k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  absProdDef_2 s z u M ≠ 0 ∧ logNorm (absProdDef_2 s z u M) ≤ polynomialRingsDef_150 k * (polynomialRingsDef_1130 k * J)

def IsLogPrimeLePred4 : Prop := FinrankLogStruct6 → ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  artinGaloisDef_10 ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (polynomialRingsDef_1130 k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (polynomialRingsDef_150 k : ℝ) * (Q' + 1) * Real.log q ≤ polynomialRingsDef_1130 k * J ∧ Real.log q ≤ polynomialRingsDef_600 k * J ∧
    Q' * Real.log q ≤ polynomialRingsDef_1130 k * J ∧ Q' * Real.log (3 + finrankExpDef F) ≤ polynomialRingsDef_1130 k * J

def LogPrimeStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ polynomialRingsDef_600 k * J → (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, mvpolyPolyDef_1270 (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤ polynomialRingsDef_928 (s := s) n k τ u (Sum.inl l) * (polynomialRingsDef_1130 k * J) ∧
    Q' * (logHeightFinrankDef_2 (absAbsDef_16 (s := s) n k q J z u c (Sum.inl l)) - mvpolyPolyDef_1270 (s := s) n k q J τ z u (Sum.inl l) * Real.log q) ≤
      polynomialRingsDef_1130 k * J) ∧
  mvpolyPolyDef_1270 (s := s) n k q J τ z u coreArithmeticDef_1746 * Real.log q ≤ polynomialRingsDef_928 (s := s) n k τ u coreArithmeticDef_1746 * (polynomialRingsDef_1130 k * J) ∧
    Q' * (logHeightFinrankDef_2 (absAbsDef_16 (s := s) n k q J z u c coreArithmeticDef_1746) - mvpolyPolyDef_1270 (s := s) n k q J τ z u coreArithmeticDef_1746 * Real.log q) ≤ polynomialRingsDef_1130 k * J

def IsLogPrimeNeZeroPred : Prop := InfPlaceFinrankLogStruct4 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ polynomialRingsDef_600 k * J → Q' * Real.log q ≤ polynomialRingsDef_1130 k * J → (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    mvpolyPolyDef_1270 (s := s) n k q J τ z u (polynomialRingsDef_220 j () a) * Real.log q ≤ polynomialRingsDef_928 (s := s) n k τ u (polynomialRingsDef_220 j () a) * (polynomialRingsDef_1130 k * J) ∧
    Q' * (logHeightFinrankDef_2 (absAbsDef_16 (s := s) n k q J z u c (polynomialRingsDef_220 j () a)) - mvpolyPolyDef_1270 (s := s) n k q J τ z u (polynomialRingsDef_220 j () a) * Real.log q) ≤
      polynomialRingsDef_1130 k * J

def IsInfPlaceLogPrimeNeZeroPred : Prop := InfPlaceFinrankLogStruct4 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ polynomialRingsDef_600 k * J → Q' * Real.log q ≤ polynomialRingsDef_1130 k * J → Q' * Real.log (3 + finrankExpDef F) ≤ polynomialRingsDef_1130 k * J →
    (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + polynomialRingsDef_1234 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ finrankExpDef F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    mvpolyPolyDef_1270 (s := s) n k q J τ z u (polynomialRingsDef_220 j () a) * Real.log q ≤ polynomialRingsDef_928 (s := s) n k τ u (polynomialRingsDef_220 j () a) * (polynomialRingsDef_1130 k * J) ∧
    Q' * (logHeightFinrankDef_2 (absAbsDef_16 (s := s) n k q J z u c (polynomialRingsDef_220 j () a)) - mvpolyPolyDef_1270 (s := s) n k q J τ z u (polynomialRingsDef_220 j () a) * Real.log q) ≤
      polynomialRingsDef_1130 k * J

def MvpolyPolyStruct380 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (IsAbsExistsPred382 Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J → Q' + 1 ≤ IsAbsExistsPred382 →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, IsMvpolyPolySubmoduleLePred6 k IsAbsExistsPred382 J (ρ i)) →
  ∀ i : PolynomialRingsStruct392 κ Unit s, IsMvpolyPolySubmoduleLePred6 (polynomialRingsDef_150 k) Q' (polynomialRingsDef_1130 k * J) (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i)

def MvpolyPolyPrimeStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : PolynomialRingsStruct392 κ Unit s,
    aeval (fun l => (absAbsDef_16 n k q J z u c l : F) / (q : F) ^ mvpolyPolyDef_1270 n k q J τ z u l) (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, absAbsDef_16 n k q J z u c (mvpolyPolyDef_1218 (ι := ι) s j) = z (u j)

def MvpolyPolyStruct384 : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R') (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (mvpolyPolySuppDef_24 (s := s) w E U) = mvpolyPolySuppDef_24 (s := s) w E (MvPolynomial.map σ U)

def MvpolyPolySuppStruct12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (ackermannBound n k τ) a ≤ suppMvpolyPolyDef n k τ ρ i) ∧
    suppMvpolyPolyDef n k τ ρ i ≤ (n + 1) * k ^ 3

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
