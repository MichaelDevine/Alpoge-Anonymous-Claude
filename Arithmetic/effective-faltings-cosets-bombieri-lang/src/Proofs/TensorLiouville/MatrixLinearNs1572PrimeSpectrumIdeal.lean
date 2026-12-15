module
public import Proofs.TensorLiouville.CorollariesEuclidExists

@[expose] public section

noncomputable section

namespace Corollaries.MatrixLinearNs1572

open NumberField IsDedekindDomain Module Polynomial AbcStatement

def IsPrimeSpectrumIdealNormIdealExistsPred40 {F : Type} [Field F] [NumberField F] (p q : Finset F) (z w : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ p, v.valuation F (z - a) < 1) ∨ ∃ b ∈ q, v.valuation F (w - b) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def ArtinGaloisNs2906 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ p q : Finset F, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 2) F) (C : ℝ), G ≠ 0 ∧
    ∀ z w : F, z ∉ p → w ∉ q → MvPolynomial.eval ![z, w] G ≠ 0 →
      ((p.card : ℝ) - 1 - ε) * ht z + ((q.card : ℝ) - 1 - ε) * ht w ≤
        IsPrimeSpectrumIdealNormIdealExistsPred40 p q z w + C

def FinrankStruct14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ArtinGaloisNs2906 F

def IsMvpolyPolyInjExistsPred10 : Prop :=
  ∀ P : Fin 4 → ℚ × ℚ, Function.Injective P → ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧
    ∀ x y : ℚ, (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = t ^ 2) →
      MvPolynomial.eval ![x, y] Q = 0

def IsTensorLiouvilleExistsPred20 (P : Fin 4 → ℚ × ℚ) : Prop :=
  ∃ i j k : Fin 4, ((P j).1 - (P i).1) * ((P k).2 - (P i).2) -
    ((P j).2 - (P i).2) * ((P k).1 - (P i).1) ≠ 0

def IsMvpolyPolyInjExistsPred : Prop :=
  ∀ P : Fin 4 → ℚ × ℚ, Function.Injective P → IsTensorLiouvilleExistsPred20 P →
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ ∀ x y : ℝ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = (t : ℝ) ^ 2) →
        MvPolynomial.eval ![x, y] Q = 0

def IsMvpolyPolyEuclidExistsPred2 : Prop :=
  ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ ∀ x y : ℝ,
    (∃ t : ℚ, x ^ 2 + y ^ 2 = (t : ℝ) ^ 2) → (∃ t : ℚ, (x - 1) ^ 2 + y ^ 2 = (t : ℝ) ^ 2) →
      (∃ t : ℚ, x ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) →
        (∃ t : ℚ, (x - 1) ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) → MvPolynomial.eval ![x, y] Q = 0

def euclidAbsDef (a b c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | a * p 0 + b * p 1 = c}

def IsEuclidNcardNeZeroPred : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (S ∩ euclidAbsDef a b c).Infinite → (S \ euclidAbsDef a b c).encard ≤ 4

def IsEuclidNcardLePred : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r → (S ∩ Metric.sphere c r).Infinite →
      (S \ Metric.sphere c r).encard ≤ 4

def IsEuclidExistsPred4 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S ∩ euclidAbsDef a b c).Infinite) ∨
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def IsEuclidNcardExistsPred6 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S \ euclidAbsDef a b c).encard ≤ 4) ∨
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ (S \ Metric.sphere c r).encard ≤ 4

def IsTensorLiouvilleEqPred56 : Prop := FinrankStruct14 → IsMvpolyPolyInjExistsPred10

def IsTensorLiouvilleEqPred36 : Prop := FinrankStruct14 → IsMvpolyPolyInjExistsPred

def IsTensorLiouvilleEqPred16 : Prop := FinrankStruct14 → IsMvpolyPolyEuclidExistsPred2

def IsTensorLiouvilleEqPred14 : Prop := IsCoprimeSeparableNatDegExistsPred → IsEuclidNcardNeZeroPred

def IsTensorLiouvilleEqPred30 : Prop := IsCoprimeSeparableNatDegExistsPred → IsEuclidNcardLePred

def IsTensorLiouvilleEqPred32 : Prop := IsEuclidExistsPred4 → IsCoprimeSeparableNatDegExistsPred → IsEuclidNcardExistsPred6

end Corollaries.MatrixLinearNs1572
