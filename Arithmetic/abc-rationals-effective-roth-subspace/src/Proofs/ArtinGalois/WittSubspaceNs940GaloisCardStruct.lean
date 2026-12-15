import Proofs.LinearRecurrence.WittSubspaceNs940SymbolsMvpolyPolySupp
import Proofs.ArtinGalois.CoreArithmeticNs1682GaloisStruct14

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs940
open NumberField IsDedekindDomain

def GaloisCardStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : primeSpectrumDef_62 L) (q : ℕ),
    LiesOver2 w q → Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ, IsLinearRecurrenceMemPred w γ

def GaloisValStruct : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : primeSpectrumDef_62 L) (P : primeSpectrumDef_62 F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), LiesOver2 w q →
        IsLinearRecurrenceMemPred w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) →
    ∀ y : F, (γ ^ (IsSubmoduleAbsSubmoduleExistsPred6 P (q : F)).toNat) (σ y) = σ y

def IsGaloisMatrixDetExistsPred : Prop :=
  CoreArithmeticNs1682.GaloisStruct14 →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : primeSpectrumDef_62 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L)
      (π : Equiv.Perm (Fin d)) (e : Fin d → ℕ),
      ArtinGaloisNs1996 ζ x g → LiesOver2 w q → d < q → IsLinearRecurrenceMemPred w γ → IsCoreArithmeticPropPred12 ζ x γ π →
      (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
      ∃ H : Fin s → LinearRecurrenceSymbolsNs d, (∀ a, (H a).perm = π ∧ (H a).IsLinearRecurrenceEqZeroPred) ∧ matrixDetDerivDef ζ x g H ≠ 0 ∧
        ∑ a, (linearRecurrenceDef_36 (wittSubspaceDef_478 w q) (x (A a)) -
            if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then
              1 - 1 / (e (A a) : ℝ)
            else 1)
          ≤ wittSubspaceDef_478 w q (Matrix.of
              fun a => g (A a)).det - wittSubspaceDef_478 w q (matrixDetDerivDef ζ x g H) -
            IsValEqPred ζ x w H

def MatrixDetLogStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (matrixLinearDef_184 : AbsoluteValue L ℝ),
    (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → LinearRecurrenceSymbolsNs d, (∀ a, (H a).perm = 1 ∧ (H a).IsLinearRecurrenceEqZeroPred) ∧ matrixDetDerivDef ζ x g H ≠ 0 ∧
      ∑ a, linearRecurrenceDef_36 (fun y => -Real.log (matrixLinearDef_184 y)) (x (A a)) -
          s * (Real.log 2 - Real.log (matrixLinearDef_184 ((d.factorial : ℕ) : L)))
        ≤ -Real.log (matrixLinearDef_184 (Matrix.of fun a => g (A a)).det) + Real.log (matrixLinearDef_184 (matrixDetDerivDef ζ x g H))

def logPrimeCardDef {L : Type} [Field L] [NumberField L] (w : Nat.Primes → primeSpectrumDef_62 L) (τ : L →+* ℂ)
    (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (wittSubspaceDef_478 (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def GaloisPrimeStruct6 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → primeSpectrumDef_62 L)
    (τ : L →+* ℂ) (y : L), (∀ q : Nat.Primes, LiesOver2 (w q) q) → y ≠ 0 → logPrimeCardDef w τ id y = 0

def GaloisIdealNormIdealStruct : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : primeSpectrumDef_62 L) (q : ℕ) (P : primeSpectrumDef_62 F), LiesOver2 w q →
    ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (IsSubmoduleAbsSubmoduleExistsPred6 P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def IsGaloisPrimeNeZeroPred : Prop :=
  GaloisIdealNormIdealStruct →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → primeSpectrumDef_62 L) (τ : L →+* ℂ) (x : F),
      (∀ q : Nat.Primes, LiesOver2 (w q) q) → x ≠ 0 →
      AbcStatement.ht x ≤ logPrimeCardDef w τ (fun v => max v 0) (σ x)

def IsGaloisPrimeValIffPred : Prop :=
  GaloisIdealNormIdealStruct →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → primeSpectrumDef_62 L) (x : F)
      (P : Nat.Primes → (L ≃ₐ[ℚ] L) → primeSpectrumDef_62 F) (S : Finset Nat.Primes),
      (∀ q : Nat.Primes, LiesOver2 (w q) q) → x ≠ 0 → x ≠ 1 →
      (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
      (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L,
          (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then
            1 - 1 / (IsSubmoduleAbsSubmoduleExistsPred6 (P q g) ((q : ℕ) : F) : ℝ)
          else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
        AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def IsArtinGaloisEqPred1548 : Prop :=
  GaloisCardStruct → CoreArithmeticNs1682.GaloisStruct14 → GaloisValStruct → IsGaloisMatrixDetExistsPred → MatrixDetLogStruct →
    GaloisPrimeStruct6 → GaloisIdealNormIdealStruct → IsGaloisPrimeNeZeroPred → IsGaloisPrimeValIffPred → WittSubspaceNs686

def artinGaloisDef_1470 {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : LinearRecurrenceSymbolsNs d :=
  ⟨π, u, i, k, false⟩

def IsGaloisNeZeroPred : Prop :=
  CoreArithmeticNs1682.GaloisStruct14 →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
      (w : primeSpectrumDef_62 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
      (k : Fin d.factorial) (e : ℕ),
      IsPrimitiveRoot ζ d.factorial → IsCoreArithmeticPropPred12 ζ x γ π →
      ζ ^ (k : ℕ) * γ ((artinGaloisDef_1470 π u i k).ArtinGaloisStruct12 ζ x) = (artinGaloisDef_1470 π u i k).ArtinGaloisStruct12 ζ x ∧
      (LiesOver2 w q → d < q → IsLinearRecurrenceMemPred w γ → (k : ℕ) ≠ 0 → 0 < e →
        (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
        (∀ j, w.valuation L (linearRecurrenceDef_50 u (x ((π ^ j) i))) ≤ 1) →
        (artinGaloisDef_1470 π u i k).ArtinGaloisStruct12 ζ x ≠ 0 →
        1 / (e : ℝ) ≤ wittSubspaceDef_478 w q ((artinGaloisDef_1470 π u i k).ArtinGaloisStruct12 ζ x))

end ExplicitBounds.WittSubspaceNs940
