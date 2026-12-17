module
public import Proofs.NumberField.NumberFieldMvpolyPoly71

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs3904

open NumberField IsDedekindDomain Module Polynomial aux_sym_4157

def aux_decl_781 {F : Type} [Field F] [NumberField F] (p q : Finset F) (z w : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ p, v.valuation F (z - a) < 1) ∨ ∃ b ∈ q, v.valuation F (w - b) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def AuxNs6306 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ p q : Finset F, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 2) F) (C : ℝ), G ≠ 0 ∧
    ∀ z w : F, z ∉ p → w ∉ q → MvPolynomial.eval ![z, w] G ≠ 0 →
      ((p.card : ℝ) - 1 - ε) * ht z + ((q.card : ℝ) - 1 - ε) * ht w ≤
        aux_decl_781 p q z w + C

def numberFieldFinrankDef_19 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → AuxNs6306 F

def mvpolyEvalDef_38 : Prop :=
  ∀ P : Fin 4 → ℚ × ℚ, Function.Injective P → ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧
    ∀ x y : ℚ, (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = t ^ 2) →
      MvPolynomial.eval ![x, y] Q = 0

def auxDef_4662 (P : Fin 4 → ℚ × ℚ) : Prop :=
  ∃ i j k : Fin 4, ((P j).1 - (P i).1) * ((P k).2 - (P i).2) -
    ((P j).2 - (P i).2) * ((P k).1 - (P i).1) ≠ 0

def mvpolyEvalDef_8 : Prop :=
  ∀ P : Fin 4 → ℚ × ℚ, Function.Injective P → auxDef_4662 P →
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ ∀ x y : ℝ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = (t : ℝ) ^ 2) →
        MvPolynomial.eval ![x, y] Q = 0

def mvpolyEvalDef_21 : Prop :=
  ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ ∀ x y : ℝ,
    (∃ t : ℚ, x ^ 2 + y ^ 2 = (t : ℝ) ^ 2) → (∃ t : ℚ, (x - 1) ^ 2 + y ^ 2 = (t : ℝ) ^ 2) →
      (∃ t : ℚ, x ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) →
        (∃ t : ℚ, (x - 1) ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) → MvPolynomial.eval ![x, y] Q = 0

def euclideanDef_2 (a b c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | a * p 0 + b * p 1 = c}

def euclideanDef_10 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (S ∩ euclideanDef_2 a b c).Infinite → (S \ euclideanDef_2 a b c).encard ≤ 4

def euclideanDistDef : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r → (S ∩ Metric.sphere c r).Infinite →
      (S \ Metric.sphere c r).encard ≤ 4

def euclideanDistDef_4 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S ∩ euclideanDef_2 a b c).Infinite) ∨
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def euclideanDistDef_5 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S \ euclideanDef_2 a b c).encard ≤ 4) ∨
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ (S \ Metric.sphere c r).encard ≤ 4

def auxDef_9271 : Prop := numberFieldFinrankDef_19 → mvpolyEvalDef_38

def auxDef_4152 : Prop := numberFieldFinrankDef_19 → mvpolyEvalDef_8

def auxDef_1193 : Prop := numberFieldFinrankDef_19 → mvpolyEvalDef_21

def auxDef_582 : Prop := auxDef_917 → euclideanDef_10

def auxDef_3168 : Prop := auxDef_917 → euclideanDistDef

def auxDef_3421 : Prop := euclideanDistDef_4 → auxDef_917 → euclideanDistDef_5

end AuxNs3019.AuxNs3904
