module
public import Proofs.NumberField.NumberFieldPolyFinrank6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly106
public import Proofs.NumberField.NumberFieldMvpolyPoly71

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

def AuxNs3092 : Prop :=
  ∀ (f : ℤ[X]) (z : ℂ), f.Monic → aeval z f = 0 → (∀ w : ℂ, aeval w f = 0 → ‖w‖ ≤ ‖z‖) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (α : 𝓞 F), Algebra.adjoin ℚ {(α : F)} = ⊤ ∧
      finrank ℚ F ≤ f.natDegree ∧ aeval α f = 0 ∧ house (α : F) = ‖z‖

def numberFieldFinrankLogDef_96 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F), Algebra.adjoin ℚ {(α : F)} = ⊤ →
    log |(discr F : ℝ)| ≤ (finrank ℚ F : ℝ) * ((finrank ℚ F : ℝ) - 1) * log (2 * max 1 (house (α : F)))

def numberFieldFinrankLogDef_49 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), log (house x) / finrank ℚ F ≤ ht x

def numberFieldLogDef_32 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : 𝓞 F), ht (y : F) ≤ log (max 1 (house (y : F)))

def numberFieldPolyFinsetDef_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℤ[X]) (x : F),
    house (aeval x p) ≤ ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)| * house x ^ k

def polyComplexNormDef_13 : Prop :=
  ∀ (f : ℤ[X]) (R : ℝ), f.Monic → 0 ≤ R → (∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R) →
    ∀ k : ℕ, k ≤ f.natDegree → |(f.coeff k : ℝ)| ≤ (f.natDegree.choose k : ℝ) * R ^ (f.natDegree - k)

def numberFieldPolyIdealDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F) (f : ℤ[X]) (i : ℤ) (v : HeightOneSpectrum (𝓞 F)),
    aeval α f = 0 → f.eval i ≠ 0 → primeDef_135 (f.eval i) → v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
    ¬ v.asIdeal ∣ Ideal.span {aeval α (derivative f)} → v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}

def numberFieldPolyIdealDef_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F) (ψ : (𝓞 F)[X]) (f : ℤ[X]) (u r : ℕ) (i y : ℤ)
    (v : HeightOneSpectrum (𝓞 F)), f.map (Int.castRingHom (𝓞 F)) = (X - Polynomial.C α) ^ u * ψ → 1 ≤ u → u < r →
    f.eval i = y ^ r → f.eval i ≠ 0 → v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
    ¬ v.asIdeal ∣ Ideal.span {ψ.eval α} → v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}

def numberFieldIdealLogDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α β : 𝓞 F) (J : ℕ), β ≠ 0 → (∀ i : ℕ, i < J → α ≠ (i : 𝓞 F)) →
    (∀ i : ℕ, i < J → ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
      v.asIdeal ∣ Ideal.span {β} ∨ v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}) →
    logSumDef_13 (polyFinsetProdDef_9 J) (α : F) ≤ J * (ht (α : F) + log (2 * J)) / 2 + ht (β : F)

def polyComplexNormDef_10 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ (J : ℕ) (R : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable →
    (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ primeDef_135 (f.eval (i : ℤ))) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R

def polyComplexNormDef_16 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ (J : ℕ) (R : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (¬ ∃ c : ℤ, f = (X + Polynomial.C c) ^ r) →
    (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R

def polyCoeffEvalDef_3 : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (∃ (J : ℕ) (B : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r → (f.map (Int.castRingHom ℚ)).Separable →
      (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ primeDef_135 (f.eval (i : ℤ))) → ∀ k : ℕ, |(f.coeff k : ℝ)| ≤ B) →
    ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r → (f.map (Int.castRingHom ℚ)).Separable →
      ¬ ∀ i : ℕ, i < M → primeDef_135 (f.eval (i : ℤ))

def polyCoeffEvalDef_2 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (∃ (J : ℕ) (B : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r → (¬ ∃ c : ℤ, f = (X + Polynomial.C c) ^ r) →
      (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∀ k : ℕ, |(f.coeff k : ℝ)| ≤ B) →
    ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
      (∀ i : ℕ, i < M → ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + Polynomial.C c) ^ r

def auxDef_678 : Prop :=
  auxDef_11699 → AuxNs3092 → numberFieldFinrankLogDef_96 → numberFieldFinrankLogDef_49 → numberFieldLogDef_32 → numberFieldPolyFinsetDef_10 → polyComplexNormDef_13 →
    numberFieldPolyIdealDef → numberFieldIdealLogDef → polyComplexNormDef_10

def auxDef_2808 : Prop :=
  auxDef_11699 → AuxNs3092 → numberFieldFinrankLogDef_96 → numberFieldFinrankLogDef_49 → numberFieldLogDef_32 → numberFieldPolyFinsetDef_10 → polyComplexNormDef_13 →
    numberFieldPolyIdealDef_6 → numberFieldIdealLogDef → polyComplexNormDef_16

def auxDef_12107 : Prop := polyComplexNormDef_10 → polyComplexNormDef_13 → polyCoeffEvalDef_3 → polyEvalDef_29

def auxDef_13018 : Prop := polyComplexNormDef_16 → polyComplexNormDef_13 → polyCoeffEvalDef_2 → polyEvalDef_9

def auxDef_1791 : Prop := polyEvalDef_29 → auxDef_5190

def mvpolyComplexEvalDef_31 (S : Set ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0

def complexSqrtDef (k : ℚ) (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * ((Real.sqrt k : ℝ) : ℂ) * Complex.I

def complexDef_365 : Prop :=
  ∀ S : Set ℂ, complexNormDef_10 S → 0 ∈ S → 1 ∈ S → (∃ z ∈ S, z.im ≠ 0) →
    ∃ k : ℚ, 0 < k ∧ complexSqrtDef k S

def complexDef_134 : Prop :=
  complexDef_365 →
    (∀ k : ℚ, 0 < k → ∀ S : Set ℂ, complexNormDef_10 S → 0 ∈ S → 1 ∈ S → complexSqrtDef k S → mvpolyComplexEvalDef_31 S) →
    ∀ S : Set ℂ, complexNormDef_10 S → mvpolyComplexEvalDef_31 S

def numberFieldRingHomAlgHomDef_24 : Prop :=
  ∀ k : ℚ, 0 < k → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K ≃ₐ[ℚ] K) (τ : K →+* ℂ),
    (∀ x : K, τ (σ x) = starRingEnd ℂ (τ x)) ∧ (∀ x, σ x = x → ∃ q : ℚ, x = q) ∧
      ∀ a b : ℚ, ∃ x : K, τ x = (a : ℂ) + (b : ℂ) * ((Real.sqrt k : ℝ) : ℂ) * Complex.I

def AuxNs2421 : Prop :=
  ∀ (K : Type) [Field K] (p : Fin 100 → K × K), ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ P.totalDegree ≤ 13 ∧
    ∀ j, MvPolynomial.eval ![(p j).1, (p j).2] P = 0

def numberFieldDef_119 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (B : ℝ), {x : K | ht x ≤ B}.Finite

def numberFieldAlgHomDef_3 {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (T : Set K) : Prop :=
  ∀ z ∈ T, ∀ w ∈ T, ∃ t : ℚ, (z - w) * σ (z - w) = (t : K) ^ 2

def numberFieldMvpolyPolyDef_20 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (σ : K ≃ₐ[ℚ] K) (T : Set K) (p : Fin 100 → K)
    (P : MvPolynomial (Fin 2) K) (f : ℚ[X]) (A : Finset K),
    numberFieldAlgHomDef_3 σ T → (∀ j, p j ∈ T) → Function.Injective p → P ≠ 0 → P.totalDegree ≤ 13 →
    (∀ j, MvPolynomial.eval ![p j, σ (p j)] P = 0) →
    A = Finset.univ.image p ∪ Finset.univ.image (fun j => σ (p j)) →
    f.map (algebraMap ℚ K) = ∏ a ∈ A, (X - Polynomial.C a) →
    ∃ c₀ : ℝ, ∀ z ∈ T, z ∉ A → MvPolynomial.eval ![z, σ z] P ≠ 0 →
      logSumDef_13 f z ≤ ((f.natDegree : ℝ) - 22) * ht z + c₀

def numberFieldMvpolyAlgHomDef_4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (T : Set K), (∀ x, σ (σ x) = x) →
    (∀ x, σ x = x → ∃ q : ℚ, x = q) → numberFieldAlgHomDef_3 σ T →
    ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ {z ∈ T | MvPolynomial.eval ![z, σ z] P ≠ 0}.Finite

def auxDef_9176 : Prop := polyDef_44 → AuxNs2421 → numberFieldDef_119 → numberFieldMvpolyPolyDef_20 → numberFieldMvpolyAlgHomDef_4

def numberFieldMvpolyRingHomDef_6 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (τ : K →+* ℂ) (S : Set ℂ),
    (∀ x : K, τ (σ x) = starRingEnd ℂ (τ x)) → S ⊆ Set.range τ →
    (∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ {z : K | τ z ∈ S ∧ MvPolynomial.eval ![z, σ z] P ≠ 0}.Finite) →
    mvpolyComplexEvalDef_31 S

def auxDef_13104 : Prop :=
  auxDef_617 → complexDef_365 → complexDef_134 → numberFieldRingHomAlgHomDef_24 → numberFieldMvpolyAlgHomDef_4 → numberFieldMvpolyRingHomDef_6 → mvpolyEuclideanEvalDef

end AuxNs3019
