module
public import Proofs.NumberField.NumberFieldMvpolyPoly82
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly106

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs3904

open NumberField IsDedekindDomain Module Polynomial aux_sym_4157

section Defs

variable {F : Type} [Field F] [NumberField F]

def aux_sym_9305 (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (-WithZero.log (v.valuation F y)).toNat

def auxDef_10480 (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (WithZero.log (v.valuation F y)).toNat

def idealLogDef (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (auxDef_10480 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def aux_sym_5075 (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_9305 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def auxDef_6652 {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F) : Prop :=
  (∀ i, v.valuation F (p i) ≤ 1) ∧ (∀ i, v.valuation F (q i) ≤ 1) ∧
    (∀ i j, i ≠ j → v.valuation F (p i - p j) = 1) ∧ ∀ i j, i ≠ j → v.valuation F (q i - q j) = 1

end Defs

def aux_sym_9995 (a b c : ℝ) : Set ℂ := {z | a * z.re + b * z.im = c}

def numberFieldDef_79 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F),
    idealLogDef y ≤ ht y ∧ (y ≠ 0 → aux_sym_5075 y ≤ ht y)

def numberFieldSumDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F)
      (v : HeightOneSpectrum (𝓞 F)) (z w : F),
    1 ≤ M → auxDef_6652 v p q → (∀ i, z ≠ p i) → (∀ i, w ≠ q i) →
      (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
      (1 < v.valuation F z ∨ 1 < v.valuation F w ∨ (∃ i, v.valuation F (z - p i) < 1) ∨
        ∃ i, v.valuation F (w - q i) < 1) →
      2 ≤ ∑ i, aux_sym_9305 v (z - p i) + auxDef_10480 v z + ∑ i, aux_sym_9305 v (w - q i) + auxDef_10480 v w

open scoped Classical in
def numberFieldFinsetSumDef_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M →
    Function.Injective p → Function.Injective q → ∃ C : ℝ, ∀ z w : F,
      (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        aux_decl_781 (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + C

def auxDef_13386 : Prop := numberFieldDef_79 → numberFieldSumDef_2 → numberFieldFinsetSumDef_4

def numberFieldMvpolyAlgHomDef_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], AuxNs6306 F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ (G : MvPolynomial (Fin 2) F) (B : ℝ), G ≠ 0 ∧ ∀ z : F,
      (∀ i, z ≠ p i) → (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        MvPolynomial.eval ![z, τ z] G ≠ 0 → ht z ≤ B

def auxDef_1586 : Prop :=
  numberFieldFinsetSumDef_4 → AuxNs3019.numberFieldAlgHomDef_6 → AuxNs3019.numberFieldLogDef_20 → numberFieldMvpolyAlgHomDef_15

def numberFieldMvpolyAlgHomDef_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], AuxNs6306 F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ G : MvPolynomial (Fin 2) F, G ≠ 0 ∧ ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) → MvPolynomial.eval ![z, τ z] G = 0

def auxDef_807 : Prop := numberFieldMvpolyAlgHomDef_15 → numberFieldMvpolyAlgHomDef_8

def numberFieldFinrankAlgHomDef_5 : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F), finrank ℚ F = 2 ∧
    ∃ (τ : F ≃ₐ[ℚ] F) (j : F), j ^ 2 = -1 ∧ τ j = -j

def numberFieldMvpolyFinrankDef_27 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ (τ : F ≃ₐ[ℚ] F) (j : F),
    j ^ 2 = -1 → τ j = -j → ∀ G : MvPolynomial (Fin 2) F, G ≠ 0 →
      ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∀ x y : ℚ,
        MvPolynomial.eval ![(x : F) + j * y, τ ((x : F) + j * y)] G = 0 →
          MvPolynomial.eval ![x, y] Q = 0

def auxDef_771 : Prop :=
  numberFieldFinrankAlgHomDef_5 → numberFieldMvpolyFinrankDef_27 → numberFieldMvpolyAlgHomDef_8 → auxDef_9271

def auxDef_13958 : Prop := mvpolyEvalDef_38 → mvpolyEvalDef_8

def auxDef_2539 : Prop := mvpolyEvalDef_8 → mvpolyEvalDef_21

def polyDef_91 : Prop :=
  ∀ f : ℚ[X], f.Separable → f.natDegree = 6 → {x : ℚ | ∃ y : ℚ, f.eval x = y ^ 2}.Finite

def auxDef_12580 : Prop := auxDef_917 → polyDef_91

def complexDef_318 : Prop :=
  ∀ S : Set ℂ, AuxNs3019.complexNormDef_10 S → 0 ∈ S → 1 ∈ S →
    {z ∈ S | z.im = 0}.Infinite → {z ∈ S | z.im ≠ 0}.encard ≤ 4

def auxDef_744 : Prop := polyDef_91 → complexDef_318

def complexDef_526 : Prop :=
  ∀ S : Set ℂ, AuxNs3019.complexNormDef_10 S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (S ∩ aux_sym_9995 a b c).Infinite → (S \ aux_sym_9995 a b c).encard ≤ 4

def auxDef_8365 : Prop := complexDef_318 → complexDef_526

def complexDistDef_2 : Prop :=
  ∀ S : Set ℂ, AuxNs3019.complexNormDef_10 S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    (S ∩ Metric.sphere c r).Infinite → (S \ Metric.sphere c r).encard ≤ 4

def auxDef_10525 : Prop := complexDef_526 → complexDistDef_2

def auxDef_12798 : Prop :=
  complexDef_526 → complexDistDef_2 → euclideanDef_10 ∧ euclideanDistDef

end AuxNs3019.AuxNs3904
