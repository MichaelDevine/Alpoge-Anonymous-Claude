module
public import Proofs.ArtinGalois.ArtinGaloisNs1996ArtinGaloisNs2880

@[expose] public section

noncomputable section

namespace Arithmetic2.AmpleCotangent.ArtinGaloisNs1996

open AbcStatement MvPolynomial Module

def MvpolyPolyIdealStruct42 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)), T.Infinite →
    ∃ I : Ideal (MvPolynomial (Fin (R + 1)) ℚ), I.IsPrime ∧ {v ∈ T | ∀ G ∈ I, aeval v G = 0}.Infinite ∧
      ∀ G ∉ I, {v ∈ T | (∀ G' ∈ I, aeval v G' = 0) ∧ aeval v G = 0}.Finite

def IsMvpolyPolyIdealIffPred22 : Prop :=
  ∀ (R : ℕ) (I : Ideal (MvPolynomial (Fin (R + 1)) ℚ)), I.IsPrime → X 0 - 1 ∈ I → (∀ i, X i ∉ I) →
    ∃ Q : ArtinGaloisNs2880 R, ∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G = 0 ↔ G ∈ I

def MvpolyPolyAbsStruct6 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)) (Q : ArtinGaloisNs2880 R),
    (∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G = 0 → ∀ v ∈ T, aeval v G = 0) →
    (∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G ≠ 0 → {v ∈ T | aeval v G = 0}.Finite) →
      Q.ConvexMeasureNs58 T

def ArtinGaloisStruct222 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)), T.Infinite →
    (∀ v ∈ T, v 0 = 1 ∧ ∀ i, v i ≠ 0) → ∃ T' ⊆ T, T'.Infinite ∧ ∃ Q : ArtinGaloisNs2880 R, Q.WittSubspaceVanishingNs2 T' ∧ Q.ConvexMeasureNs58 T'

def IsArtinGaloisEqPred2134 : Prop := MvpolyPolyIdealStruct42 → IsMvpolyPolyIdealIffPred22 → MvpolyPolyAbsStruct6 → ArtinGaloisStruct222

def MatrixLinearNs1516 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG →
    ∃ (n : ℕ) (_ : Basis (Fin n) K (Derivation ℚ K K)), n = 0 → Algebra.IsAlgebraic ℚ K

def ArtinGaloisStruct422 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)) (Q : ArtinGaloisNs2880 R), T.Infinite →
    Q.ConvexMeasureNs58 T → ¬ Algebra.IsAlgebraic ℚ Q.K

def ArtinGaloisStruct558 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R n k : ℕ) (x : Fin (R + 1) → K) (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K))
    (e : Fin k → Fin (R + 1)) (b : Fin k), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → x (e b) = 1 →
    (∀ i, i ∉ Set.range e → IsAlgebraic ℚ (x i)) → ∃ I, matrix_linear_dvd_of_ideal_prime_lem x deriv_sum_eq_of_coeff_lem e I ≠ 0

def MvpolyPolyDerivStruct22 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : ℕ) (x : Fin (R + 1) → K) (d : Derivation ℚ K K)
    (G : MvPolynomial (Fin (R + 1)) ℚ), d (aeval x G) = ∑ i, d (x i) * aeval x (pderiv i G)

def ArtinGaloisStruct476 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (d : Derivation ℚ K K) (a : K), IsAlgebraic ℚ a → d a = 0

def MvpolyPolyDerivStruct44 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (θ : F), Algebra.adjoin ℚ {θ} = ⊤ → ∀ (k : ℕ) (G : MvPolynomial (Fin k) F),
    ∃ G' : MvPolynomial (Fin (k + 2)) ℚ, ∀ z : Fin k → F,
      aeval (mvpolyPolyDerivDef_2 z θ) G' = eval z G ∧ ∀ l, aeval (mvpolyPolyDerivDef_2 z θ) (pderiv (artinGaloisDef_96 l) G') = eval z (pderiv l G)

end Arithmetic2.AmpleCotangent.ArtinGaloisNs1996
