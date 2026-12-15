module
public import Proofs.LinearRecurrence.ArtinGaloisNs2960SymbolsMvpolyPolySupp
public import Proofs.ArtinGalois.WittSubspaceWeightsNs4GaloisStruct26

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core NumberField IsDedekindDomain

def GaloisCardStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : CoreArithmeticInjNs2 L) (q : ℕ), Over w q → Nat.card (L ≃ₐ[ℚ] L) < q →
    ∃ γ, IsLinearRecurrenceMemPred w γ

def GaloisValStruct : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : CoreArithmeticInjNs2 L)
    (P : CoreArithmeticInjNs2 F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → IsLinearRecurrenceMemPred w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) → ∀ y : F, (γ ^ (nat_deg_exists_lem P (q : F)).toNat) (σ y) = σ y

def IsGaloisMatrixDetExistsPred : Prop :=
  WittSubspaceWeightsNs4.GaloisStruct26 → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
    (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : CoreArithmeticInjNs2 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d))
    (e : Fin d → ℕ), ArtinGaloisNs1996 ζ x g → Over w q → d < q → IsLinearRecurrenceMemPred w γ → IsCoreArithmeticPropPred12 ζ x γ π →
    (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → LinearRecurrenceSymbolsNs d, (∀ a, (H a).perm = π ∧ (H a).IsLinearRecurrenceEqZeroPred) ∧ matrixDetDerivDef ζ x g H ≠ 0 ∧
      ∑ a, (linearRecurrenceDef_36 (matrix_linear_eventually_lem_124 w q) (x (A a)) -
          if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1)
        ≤ matrix_linear_eventually_lem_124 w q (Matrix.of fun a => g (A a)).det - matrix_linear_eventually_lem_124 w q (matrixDetDerivDef ζ x g H) - IsValEqPred ζ x w H

def MatrixDetLogStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (matrixLinearDef_184 : AbsoluteValue L ℝ), (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → LinearRecurrenceSymbolsNs d, (∀ a, (H a).perm = 1 ∧ (H a).IsLinearRecurrenceEqZeroPred) ∧ matrixDetDerivDef ζ x g H ≠ 0 ∧
      ∑ a, linearRecurrenceDef_36 (fun y => -Real.log (matrixLinearDef_184 y)) (x (A a)) - s * (Real.log 2 - Real.log (matrixLinearDef_184 ((d.factorial : ℕ) : L)))
        ≤ -Real.log (matrixLinearDef_184 (Matrix.of fun a => g (A a)).det) + Real.log (matrixLinearDef_184 (matrixDetDerivDef ζ x g H))

def logPrimeCardDef {L : Type} [Field L] [NumberField L] (w : Nat.Primes → CoreArithmeticInjNs2 L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (matrix_linear_eventually_lem_124 (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def GaloisPrimeStruct6 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → CoreArithmeticInjNs2 L) (τ : L →+* ℂ) (y : L),
    (∀ q : Nat.Primes, Over (w q) q) → y ≠ 0 → logPrimeCardDef w τ id y = 0

def GaloisIdealNormIdealStruct : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : CoreArithmeticInjNs2 L)
    (q : ℕ) (P : CoreArithmeticInjNs2 F), Over w q → ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (nat_deg_exists_lem P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def IsGaloisPrimeNeZeroPred : Prop :=
  GaloisIdealNormIdealStruct → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → CoreArithmeticInjNs2 L) (τ : L →+* ℂ) (x : F),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → AbcStatement.ht x ≤ logPrimeCardDef w τ (fun v => max v 0) (σ x)

def IsGaloisPrimeValIffPred : Prop :=
  GaloisIdealNormIdealStruct → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → CoreArithmeticInjNs2 L) (x : F) (P : Nat.Primes → (L ≃ₐ[ℚ] L) → CoreArithmeticInjNs2 F) (S : Finset Nat.Primes),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → x ≠ 1 →
    (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
    (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then 1 - 1 / (nat_deg_exists_lem (P q g) ((q : ℕ) : F) : ℝ)
        else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
      AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def IsArtinGaloisEqPred1548 : Prop :=
  GaloisCardStruct → WittSubspaceWeightsNs4.GaloisStruct26 → GaloisValStruct → IsGaloisMatrixDetExistsPred → MatrixDetLogStruct → GaloisPrimeStruct6 → GaloisIdealNormIdealStruct → IsGaloisPrimeNeZeroPred →
    IsGaloisPrimeValIffPred → WittSubspaceNs686

def ValStruct56 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : CoreArithmeticInjNs2 L) (γ : L ≃ₐ[ℚ] L), IsCoreArithmeticLePred428 w γ → ∀ y, w.valuation L (γ y) = w.valuation L y

def artinGaloisDef_1470 {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) : LinearRecurrenceSymbolsNs d :=
  ⟨π, u, i, k, false⟩

def SumStruct88 : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (π : Equiv.Perm (Fin d))
    (u : Fin 3) (i : Fin d), IsPrimitiveRoot ζ d.factorial →
    ∑ k, (artinGaloisDef_1470 π u i k).ArtinGaloisStruct12 ζ x = (d.factorial : L) * linearRecurrenceDef_50 u (x i) ∧
    ∑ k, (artinGaloisDef_1470 π u i k).deriv_sum_eq_lem_42 ζ x g = (d.factorial : L) • (linearRecurrenceDef_34 u (x i) • g i)

def IsGaloisNeZeroPred : Prop :=
  WittSubspaceWeightsNs4.GaloisStruct26 → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (w : CoreArithmeticInjNs2 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (e : ℕ),
    IsPrimitiveRoot ζ d.factorial → IsCoreArithmeticPropPred12 ζ x γ π →
    ζ ^ (k : ℕ) * γ ((artinGaloisDef_1470 π u i k).ArtinGaloisStruct12 ζ x) = (artinGaloisDef_1470 π u i k).ArtinGaloisStruct12 ζ x ∧
    (Over w q → d < q → IsLinearRecurrenceMemPred w γ → (k : ℕ) ≠ 0 → 0 < e → (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
      (∀ j, w.valuation L (linearRecurrenceDef_50 u (x ((π ^ j) i))) ≤ 1) → (artinGaloisDef_1470 π u i k).ArtinGaloisStruct12 ζ x ≠ 0 →
      1 / (e : ℝ) ≤ matrix_linear_eventually_lem_124 w q ((artinGaloisDef_1470 π u i k).ArtinGaloisStruct12 ζ x))

def MatrixDetValStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : CoreArithmeticInjNs2 L) {s : ℕ} {ι : Type} [Fintype ι] (u : Fin s → ι → Fin s → L),
    (Matrix.of fun a => ∑ k, u a k).det ≠ 0 → ∃ κ : Fin s → ι, (Matrix.of fun a => u a (κ a)).det ≠ 0 ∧
      w.valuation L (Matrix.of fun a => ∑ k, u a k).det ≤ w.valuation L (Matrix.of fun a => u a (κ a)).det

def ValStruct16 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : CoreArithmeticInjNs2 L) (q : ℕ) (y : L), y ≠ 0 → y ≠ 1 → Over w q →
    ∃ u : Fin 3, w.valuation L (linearRecurrenceDef_50 u y) ≤ 1 ∧
      linearRecurrenceDef_36 (matrix_linear_eventually_lem_124 w q) y = matrix_linear_eventually_lem_124 w q (linearRecurrenceDef_50 u y) - matrix_linear_eventually_lem_124 w q (linearRecurrenceDef_34 u y) ∧
      (w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 → matrix_linear_eventually_lem_124 w q (linearRecurrenceDef_50 u y) = 0)

def IsArtinGaloisEqPred1550 : Prop := ValStruct56 → SumStruct88 → IsGaloisNeZeroPred → MatrixDetValStruct → ValStruct16 → IsGaloisMatrixDetExistsPred

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
