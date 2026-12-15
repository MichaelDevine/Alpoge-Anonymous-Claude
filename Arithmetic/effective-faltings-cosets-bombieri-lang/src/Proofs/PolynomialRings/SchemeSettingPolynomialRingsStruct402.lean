module
public import Proofs.ArtinGalois.SchemeSettingMvpolyPoly54

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SchemeSetting
open MvPolynomial Arithmetic2.V.EffectiveForm

def PolynomialRingsStruct402 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
  A.FG → HasTrdeg k K n → ringKrullDim A ≤ n

def MvpolyPolyIdealStruct82 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (n N : ℕ) (A : Subalgebra k K) (a : Fin N → A), Algebra.adjoin k (Set.range a) = ⊤ → HasTrdeg k K n →
    (∀ y : K, ∃ b s : K, b ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = b / s) → ∀ (m : Ideal A) [m.IsMaximal],
      IsRegularLocalRing (Localization.AtPrime m) →
        ∃ (g : Fin (N - n) → MvPolynomial (Fin N) k) (e : Fin (N - n) ↪ Fin N),
          (∀ i, aeval a (g i) = 0) ∧ aeval a (Matrix.of fun i j => pderiv (e j) (g i)).det ∉ m

def IsPolynomialRingsEqPred172 : Prop := PolynomialRingsStruct402 → MvpolyPolyIdealStruct82

def MvpolyPolyMatrixStruct66 : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n N : ℕ) (y : Fin a → K) (x : Fin N → K),
  gen (Sum.elim y x) = ⊤ → ∀ (g : Fin (N - n) → MvPolynomial (Fin N) (gen y)) (e : Fin (N - n) ↪ Fin N),
    (∀ i, aeval x (g i) = 0) → aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det ≠ 0 →
      ∃ A : SchemesCurvesNs632 y n, ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → (∀ i, x i ∈ O) →
        (aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det)⁻¹ ∈ O → ∀ i, A.x i ∈ O

def IsPolynomialRingsEqPred1140 : Prop := MvpolyPolyIdealStruct82 → MvpolyPolyMatrixStruct66 → SchemesCurvesNs148

end Arithmetic2.V.SchemeSetting
