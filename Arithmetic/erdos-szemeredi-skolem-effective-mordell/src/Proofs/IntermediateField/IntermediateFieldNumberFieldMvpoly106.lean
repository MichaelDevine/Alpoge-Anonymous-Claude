module
public import Proofs.NumberField.NumberFieldMvpolyPoly71

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Module Polynomial aux_sym_4157

section Defs

variable {F : Type} [Field F] [NumberField F]

def finrankIdealLogDef_7 (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F y),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def finrankIdealExpDef (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y ≤ WithZero.exp (-2)),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def algHomDef_70 (τ : F ≃ₐ[ℚ] F) (T : Set F) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ q : ℚ, (x - y) * τ (x - y) = (q : F) ^ 2

open scoped Classical in
def algHomFinsetDef_11 (τ : F ≃ₐ[ℚ] F) {n : ℕ} (p : Fin n → F) : Finset F :=
  Finset.univ.image p ∪ Finset.univ.image (fun i => τ (p i))

open scoped Classical in
def polyFinsetProdDef_14 {n : ℕ} (p : Fin n → F) : ℚ[X] :=
  ∏ m ∈ Finset.univ.image (fun i => minpoly ℚ (p i)), m

def mvpolyAlgHomEvalDef_3 (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F) :
    Prop :=
  algHomDef_70 τ T ∧ Function.Injective p ∧ (∀ i, p i ∈ T) ∧
    ∀ i, MvPolynomial.eval ![p i, τ (p i)] P = 0

end Defs

def primeDef_137 (D m : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → ¬ (p : ℤ) ∣ D → (p : ℤ) ^ 2 ∣ m

def polyEvalDef_11 (g : ℤ[X]) (J : ℕ) : Prop :=
  ∀ i < J, g.eval (i : ℤ) ≠ 0 ∧ primeDef_137 g.discr (g.eval (i : ℤ))

def polyFinsetProdDef_9 (J : ℕ) : ℚ[X] := ∏ i ∈ Finset.range J, (X - C (i : ℚ))

def numberFieldDef_93 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → finrankIdealExpDef y ≤ ht y / 2

def numberFieldDef_153 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), finrankIdealLogDef_7 y ≤ ht y

def numberFieldLogDef_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℤ), n ≠ 0 →
    sumDef_48 (n : F) ≤ Real.log |(n : ℝ)|

def numberFieldLogDef_20 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : F), ht (x - y) ≤ ht x + ht y + Real.log 2

def numberFieldLogDef_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ht (n : F) ≤ Real.log (n + 1)

def numberFieldDef_232 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), 0 ≤ ht x

def numberFieldFinrankRingHomDef_49 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (φ : F →+* ℂ) (x : F), Real.log (max 1 ‖φ x‖) ≤ finrank ℚ F * ht x

def numberFieldAlgHomDef_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (x : F), ht (τ x) = ht x

def numberFieldMvpolyEvalDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F), ∃ C : ℝ, ∀ z w : F,
    ht (MvPolynomial.eval ![z, w] P) ≤ P.totalDegree * (ht z + ht w) + C

def numberFieldPolyExpDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (g : ℤ[X]) (x : F) (i : ℤ) (v : HeightOneSpectrum (𝓞 F)), g.Monic → aeval x g = 0 →
    g.eval i ≠ 0 → primeDef_137 g.discr (g.eval i) → v.valuation F (x - (i : F)) < 1 →
      v.valuation F (g.discr : F) = 1 → v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)

def polyDef_52 : Prop :=
  ∀ J : ℕ, (polyFinsetProdDef_9 J).Separable ∧ (polyFinsetProdDef_9 J).natDegree = J

def numberFieldPolyLogDef_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (g : ℤ[X]) (x : F) (J : ℕ), g.Monic → g.discr ≠ 0 → aeval x g = 0 →
    polyEvalDef_11 g J →
    logSumDef_13 (polyFinsetProdDef_9 J) x ≤
      Real.log |(g.discr : ℝ)| + ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2

def auxDef_1287 : Prop :=
  numberFieldDef_93 → numberFieldLogDef_6 → numberFieldPolyExpDef_2 → numberFieldPolyLogDef_4

def numberFieldPolyFinrankDef_17 : Prop :=
  ∀ d J : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (g : ℤ[X]) (x : F), g.Monic → g.discr ≠ 0 →
    aeval x g = 0 → polyEvalDef_11 g J → ((J : ℝ) / 2 - 2) * ht x ≤
      Real.log |(g.discr : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / d + C

def auxDef_7318 : Prop :=
  auxDef_11699 → polyDef_52 → numberFieldPolyLogDef_4 → numberFieldLogDef_20 → numberFieldLogDef_11 →
    numberFieldPolyFinrankDef_17

def intermediateFieldNumberFieldFinrankDef_28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (B : ℝ), 1 ≤ B → IsIntegral ℤ x →
    IntermediateField.adjoin ℚ ({x} : Set F) = ⊤ →
    (∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) →
      Real.log |(NumberField.discr F : ℝ)| ≤
        finrank ℚ F * ((finrank ℚ F : ℝ) - 1) * Real.log (2 * B)

def polyComplexNormDef_2 : Prop :=
  ∀ (g : ℤ[X]) (B : ℝ), g.Monic → 1 ≤ B →
    (∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B) →
    Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log (2 * B)

def AuxNs4643 : Prop :=
  ∀ r : ℕ, ∃ J : ℕ, ∃ B : ℝ, ∀ g : ℤ[X], g.Monic → g.natDegree ≤ r →
    g.discr ≠ 0 →
    polyEvalDef_11 g J → ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B

def auxDef_7651 : Prop :=
  numberFieldPolyFinrankDef_17 → numberFieldFinrankRingHomDef_49 → numberFieldDef_232 → intermediateFieldNumberFieldFinrankDef_28 →
    polyComplexNormDef_2 →
    AuxNs4643

def polyComplexNormDef_8 : Prop :=
  ∀ (r : ℕ) (B : ℝ),
    {g : ℤ[X] | g.Monic ∧ g.natDegree ≤ r ∧
      ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B}.Finite

def polyDef_92 : Prop := ∀ (g : ℤ[X]) (k : ℤ), (g.comp (X + C k)).discr = g.discr

def polyDef_197 : Prop :=
  ∀ f : ℤ[X], f.Monic → ((f.map (Int.castRingHom ℚ)).Separable ↔ f.discr ≠ 0)

def auxDef_12610 : Prop :=
  AuxNs4643 → polyComplexNormDef_8 → polyDef_92 → polyDef_197 → polyEvalDef_29

def auxDef_5816 : Prop := polyDef_197 → polyEvalDef_29 → auxDef_5190

def polyDef_173 : Prop :=
  ∀ f : ℤ[X], f.Monic → 1 ≤ f.natDegree →
    ∃ g : ℤ[X], g.Monic ∧ 1 ≤ g.natDegree ∧
    g.discr ≠ 0 ∧ g ∣ f ∧ f ∣ g ^ f.natDegree

def polyEvalDef_26 : Prop :=
  ∀ (r : ℕ) (f g : ℤ[X]) (k y : ℤ), g.Monic → 2 ≤ g.natDegree → g.discr ≠ 0 →
    f.natDegree = r → g ∣ f → f ∣ g ^ r → f.eval k = y ^ r → f.eval k ≠ 0 →
      primeDef_137 g.discr (g.eval k)

def auxDef_1450 : Prop :=
  AuxNs4643 → polyComplexNormDef_8 → polyDef_92 → polyDef_173 → polyEvalDef_26 →
    polyEvalDef_9

def complexNormDef_10 (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, ‖z - w‖ = (q : ℝ)

def mvpolyComplexEvalDef_12 : Prop :=
  ∀ S : Set ℂ, complexNormDef_10 S → ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
    ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0

def AuxNs40 : Prop :=
  ∀ S : Set ℂ, complexNormDef_10 S →
    (∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 1 ∧
      ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0) ∨
    ∃ (K : IntermediateField ℚ ℂ) (a b : ℂ), finrank ℚ K = 2 ∧ a ≠ 0 ∧
      (∀ x ∈ K, starRingEnd ℂ x ∈ K) ∧ (∃ x ∈ K, starRingEnd ℂ x ≠ x) ∧
      (∀ z ∈ S, a * z + b ∈ K) ∧
      ∀ z ∈ S, ∀ w ∈ S,
        ∃ q : ℚ, a * (z - w) * starRingEnd ℂ (a * (z - w)) = (q : ℂ) ^ 2

def numberFieldMvpolyFinrankDef_24 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl → ∀ T : Set F,
    algHomDef_70 τ T → ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧
      ∀ x ∈ T, MvPolynomial.eval ![x, τ x] P = 0

def auxDef_7656 : Prop := AuxNs40 → numberFieldMvpolyFinrankDef_24 → mvpolyComplexEvalDef_12

def auxDef_617 : Prop := mvpolyComplexEvalDef_12 → mvpolyEuclideanEvalDef

def auxDef_12848 : Prop := mvpolyEuclideanEvalDef → euclideanDef_6

def mvpolyFinsetCardDef_8 : Prop :=
  ∀ (F : Type) [Field F] (s : Finset (F × F)), s.card ≤ 100 → ∃ P : MvPolynomial (Fin 2) F,
    P ≠ 0 ∧ P.totalDegree ≤ 13 ∧ ∀ p ∈ s, MvPolynomial.eval ![p.1, p.2] P = 0

def numberFieldPolyFinrankDef_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (n : ℕ) (p : Fin n → F),
    (polyFinsetProdDef_14 p).Separable ∧ (polyFinsetProdDef_14 p).natDegree = (algHomFinsetDef_11 τ p).card ∧
      ∀ z : F, aeval z (polyFinsetProdDef_14 p) = ∏ ρ ∈ algHomFinsetDef_11 τ p, (z - ρ)

def numberFieldAlgHomExpDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (τ : F ≃ₐ[ℚ] F) (v : HeightOneSpectrum (𝓞 F)) (w : F) (q : ℚ),
    w * τ w = (q : F) ^ 2 → v.valuation F w = WithZero.exp (-1) → v.valuation F (τ w) ≠ 1

def numberFieldMvpolyCoeffDef_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (P : MvPolynomial (Fin 2) F) (v : HeightOneSpectrum (𝓞 F)) (a b a' b' : F),
    (∀ m, v.valuation F (P.coeff m) ≤ 1) → v.valuation F a ≤ 1 → v.valuation F b ≤ 1 →
      v.valuation F a' ≤ 1 → v.valuation F b' ≤ 1 → v.valuation F (a - a') < 1 →
        v.valuation F (b - b') < 1 → MvPolynomial.eval ![a', b'] P = 0 →
          v.valuation F (MvPolynomial.eval ![a, b] P) < 1

open scoped Classical in
def AuxNs4620 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 →
    ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F), mvpolyAlgHomEvalDef_3 τ T p P →
      ∃ C : ℝ, ∀ z ∈ T, (∀ i, z ≠ p i ∧ z ≠ τ (p i)) → MvPolynomial.eval ![z, τ z] P ≠ 0 →
        logSumDef_13 (polyFinsetProdDef_14 p) z ≤ finrankIdealLogDef_7 z + finrankIdealLogDef_7 (τ z) +
          sumDef_48 (MvPolynomial.eval ![z, τ z] P) + ∑ i, ht (z - p i) / 2 +
            ∑ ρ ∈ algHomFinsetDef_11 τ p \ Finset.univ.image p, ht (z - ρ) + C

def auxDef_5743 : Prop :=
  numberFieldDef_93 → numberFieldDef_15 → numberFieldAlgHomExpDef → numberFieldMvpolyCoeffDef_8 →
    numberFieldPolyFinrankDef_12 → AuxNs4620

def numberFieldMvpolyFinrankDef_79 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 →
    ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F), mvpolyAlgHomEvalDef_3 τ T p P →
      P.totalDegree ≤ 13 → ∃ C : ℝ, ∀ z ∈ T, (∀ i, z ≠ p i ∧ z ≠ τ (p i)) →
        MvPolynomial.eval ![z, τ z] P ≠ 0 → ht z ≤ C

def auxDef_10617 : Prop :=
  numberFieldFinrankDef_61 → AuxNs4620 → numberFieldPolyFinrankDef_12 → numberFieldDef_153 → numberFieldDef_15 →
    numberFieldMvpolyEvalDef → numberFieldAlgHomDef_6 → numberFieldLogDef_20 → numberFieldDef_232 → numberFieldMvpolyFinrankDef_79

def auxDef_11186 : Prop := mvpolyFinsetCardDef_8 → numberFieldMvpolyFinrankDef_79 → numberFieldMvpolyFinrankDef_24

end AuxNs3019
