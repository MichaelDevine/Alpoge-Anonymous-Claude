module
public import Proofs.ArtinGalois.SchemeSettingMvpolyPoly54

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SchemeSetting
open MvPolynomial

def MvpolyPolySuppStruct8 : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (ξ : ℕ → K) (W : MvPolynomial ℕ ℤ),
  W ∈ supported ℤ (Set.Iio (a + n + 1)) → aeval ξ W = 0 →
    (∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ξ f = 0 → W ∣ f) →
    (∀ κ : K, ∃ D p : MvPolynomial ℕ ℤ, D ∈ supported ℤ (Set.Iio (a + n)) ∧ p ∈ supported ℤ (Set.Iio (a + n + 1)) ∧
      aeval ξ D ≠ 0 ∧ aeval ξ D * κ = aeval ξ p) →
    ∀ (J : ℕ) (A : Fin J → SchemesCurvesNs632 (fun i : Fin a => ξ i) n), IsArtinGaloisExistsPred A →
      ∃ P : PolynomialRingsNs1712, P.1.val X = W ∧ P.check a (a + n) = true

def IsPolynomialRingsEqPred834 : Prop := IsMvpolyPolyDerivIffPred → MvpolyPolySuppStruct8

def IsPolynomialRingsEqPred1020 : Prop := MvpolyPolySuppStruct8 → IsArtinGaloisEqPred1366

end Arithmetic2.V.SchemeSetting
