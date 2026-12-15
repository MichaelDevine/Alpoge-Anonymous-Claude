import Proofs.ArtinGalois.UniformPoints2ComputableIffPred6
import Proofs.ArtinGalois.UniformPoints2Hyperbolic

set_option autoImplicit false
namespace UniformPoints2.GeneralPosition
open MvPolynomial IntermediateField DynamicalSetting GT PolynomialRingsNs Set NumberField Module Height
open UniformBounds.GeneralPosition (CutOutInWeight points_2)
open ArtinGaloisNs928 (genus)

def Bounded2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ n : ℕ, ∀ m ≥ G n, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  UniformBounds.CoreArithmeticNs184 k K → GeneralType k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → adjoin k {a | ∃ g g', Regular2 D m g ∧ Regular2 D m g' ∧ a = g / g'} = ⊤
def IsNcardAbsLePred36 : Prop := IsComputableIffPred6 fun _ B k L _ _ _ => {W : IntermediateField k L | GeneralType k W}.encard ≤ B
def PolynomialRingsNs4 : Prop := IsComputableIffPred6 fun _ B k L _ _ _ => ∀ (W : Type) [Field W] [Algebra k W], GeneralType k W → ENat.card (W →ₐ[k] L) ≤ B
def Uniform2 : Prop := Uniformly fun _ B K X => (∃ e, UniformBounds.GeneralPosition.Dominates e X) → CoreArithmeticNs198 B K X
def Lang : Prop := Uniformly fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points_2 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ UniformBounds.GeneralPosition.Dominates e Z
def Count2 : Prop := Uniformly fun {k _ N} _ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType k (adjoin k (range ξ))) → (points_2 K X).encard ≤ B
def Hyperbolic : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ) (X : Set (Fin N → k)), N ≤ σ → CutOutInWeight σ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → GeneralType k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ G σ ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [MatrixLinearNs232 k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, deg_ne_lem k (y i) ≤ G σ * (genus k E - 1)
def MatrixLinearNs2764 (q : ℕ → ∀ (Ω : Type) [Field Ω] {σ N : ℕ}, (Fin σ → MvPolynomial (Fin N) Ω) → MvPolynomial (Fin N) Ω → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (Ω k R : Type) [Field Ω] [Field k] [IsAlgClosed k] [CharZero k] [Field R] [Algebra Ω k] [Algebra k R] (σ N : ℕ)
    (T : Fin σ → MvPolynomial (Fin N) Ω) (ξ : Fin N → R), N ≤ σ → (∀ i, (T i).totalDegree ≤ σ) →
    (∀ P : MvPolynomial (Fin N) k, aeval ξ P = 0 ↔ ∀ x : Fin N → k, (∀ i, aeval x (T i) = 0) → eval x P = 0) → adjoin k (range ξ) ≠ ⊥ → GeneralType k (adjoin k (range ξ)) →
      ∃ P : MvPolynomial (Fin N) Ω, P.totalDegree ≤ G σ ∧ (∃ x : Fin N → k, (∀ i, aeval x (T i) = 0) ∧ aeval x P ≠ 0) ∧ q (G σ) Ω T P
def IsCoeffNeZeroPred : Prop := MatrixLinearNs2764 fun B Ω _ _ N T P => ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [Algebra k E] [MatrixLinearNs232 k E] [Algebra Ω E] (H : ℕ),
  (∀ i α, deg_ne_lem k (algebraMap Ω E ((T i).coeff α)) ≤ H) → (∀ α, deg_ne_lem k (algebraMap Ω E (P.coeff α)) ≤ B * H) ∧
    ∀ y : Fin N → E, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 → ∀ i, deg_ne_lem k (y i) ≤ B * (H + genus k E)
def CoreArithmeticNs2644 : Prop := MatrixLinearNs2764 fun B Ω _ _ N T P => ∀ (F : Type) [Field F] [NumberField F] [Algebra Ω F] (H : ℝ),
  (∀ i α, logHeight₁ (algebraMap Ω F ((T i).coeff α)) ≤ H) → (∀ α, logHeight₁ (algebraMap Ω F (P.coeff α)) ≤ B * (H + finrank ℚ F)) ∧
    ∀ y : Fin N → F, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 →
      ∀ i, logHeight₁ (y i) ≤ B * (H + Real.log |(discr F : ℝ)| + finrank ℚ F * (1 + Real.log (finrank ℚ F)) ^ B)
def MeasurableExpAbsStruct : Prop := Bounded2 ∧ IsNcardAbsLePred36 ∧ PolynomialRingsNs4
def PointBounds : Prop := Uniform2 ∧ Lang ∧ Count2
def Heights : Prop := Hyperbolic ∧ IsCoeffNeZeroPred ∧ CoreArithmeticNs2644
end UniformPoints2.GeneralPosition
