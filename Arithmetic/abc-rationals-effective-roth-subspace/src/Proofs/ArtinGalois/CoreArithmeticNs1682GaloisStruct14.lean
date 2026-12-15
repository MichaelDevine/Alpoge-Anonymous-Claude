import Proofs.WittSubspace.WittSubspaceNs940PrimeSpectrum62

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1682

open NumberField

def GaloisStruct14 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : WittSubspaceNs940.primeSpectrumDef_62 L) (q : ℕ)
    (y : L), WittSubspaceNs940.LiesOver2 w q → (∀ h, WittSubspaceNs940.IsSchemesCurvesExistsPred16 w h → h y = y) →
    ∃ n : ℤ, WittSubspaceNs940.wittSubspaceDef_478 w q y = n

def PadicValAbsStruct2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : WittSubspaceNs940.primeSpectrumDef_62 L) (q : ℕ) (v : ℤ) (y y' : L),
    WittSubspaceNs940.LiesOver2 w q → v ≠ 0 → y * y' = 1 →
    IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') →
    |WittSubspaceNs940.wittSubspaceDef_478 w q y| ≤ padicValInt q v

def PadicValValStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : WittSubspaceNs940.primeSpectrumDef_62 L) (q : ℕ),
    WittSubspaceNs940.LiesOver2 w q →
    (∀ a : ℚ, a ≠ 0 → WittSubspaceNs940.wittSubspaceDef_478 w q (a : L) = padicValRat q a) ∧
    (∀ y y' : L, y ≠ 0 → y' ≠ 0 →
      WittSubspaceNs940.wittSubspaceDef_478 w q (y * y') =
        WittSubspaceNs940.wittSubspaceDef_478 w q y + WittSubspaceNs940.wittSubspaceDef_478 w q y') ∧
    ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ WittSubspaceNs940.wittSubspaceDef_478 w q y) ∧
      (w.valuation L y = 1 ↔ WittSubspaceNs940.wittSubspaceDef_478 w q y = 0)

def IsAbsExistsPred50 : Prop :=
  ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
    ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def PadicValLogPrimeStruct2 : Prop :=
  ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (matrix_linear_eq_lem_6312 : Nat.Primes → ℕ), v ≠ 0 →
    (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → matrix_linear_eq_lem_6312 q ≤ 2 * padicValInt q v) →
    ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
      ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = Arithmetic2.artinGaloisDef v ∧
      (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * Arithmetic2.artinGaloisDef v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = matrix_linear_eq_lem_6312 q

def IsPadicValLogPrimeNeZeroPred : Prop :=
  ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
    (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
    ∑ q ∈ Ps, Real.log (q : ℕ) ≤ Arithmetic2.artinGaloisDef v / A + Arithmetic2.artinGaloisDef E + δ ^ 2

end ExplicitBounds.CoreArithmeticNs1682
