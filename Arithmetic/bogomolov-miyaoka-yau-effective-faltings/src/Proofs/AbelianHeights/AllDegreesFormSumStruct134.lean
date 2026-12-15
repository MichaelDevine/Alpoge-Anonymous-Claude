import Proofs.MatrixLinear.AllDegreesFormFieldSubmoduleExistsPred112

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField MvPolynomial Module IsDedekindDomain

def SumStruct134 {R : Type} [CommRing R] (m : ℕ) (z : R) : Prop :=
  ∀ (r : ℕ) (s : Fin r → R), Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P) →
    ∃ P : MvPolynomial (Fin r) ℤ, ∀ μ : Fin r →₀ ℕ, μ.degree < m →
      (aeval (fun i => (C (s i) + X i : MvPolynomial (Fin r) R)) P).coeff μ = (C z : MvPolynomial (Fin r) R).coeff μ

def idealFinrankLogDef_2 (m : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  40 * m ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + discrFinrankLogDef_4 F)

def idealDef_192 (F : Type) [Field F] [NumberField F] : Ideal (𝓞 F) :=
  differentIdeal ℤ (𝓞 F) * (differentIdeal ℤ (𝓞 F)).radical

def AbelianHeightsStruct108 : Prop := ∀ (R : Type) [CommRing R] (m : ℕ), (∀ c : ℤ, SumStruct134 m (c : R)) ∧
  (∀ x y : R, SumStruct134 m x → SumStruct134 m y → SumStruct134 m (x + y) ∧ SumStruct134 m (x - y) ∧ SumStruct134 m (x * y)) ∧
  ∀ (m' : ℕ) (x : R), m' ≤ m → SumStruct134 m x → SumStruct134 m' x

def IdealStruct50 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  δ • KaehlerDifferential.D ℤ (𝓞 F) x = 0

def IdealStruct28 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  SumStruct134 m (δ ^ m ^ 3 * x)

def SchemesCurvesNs710 : Prop := ∀ (R : Type) [CommRing R] (x : R), KaehlerDifferential.D ℤ R x = 0 → SumStruct134 2 x

def AbelianHeightsNs228 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F),
  (∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ idealDef_192 F → ¬ v.asIdeal ^ (e + 1) ∣ idealDef_192 F →
    ∃ (y : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ (e - 1) ∧ 0 < N ∧ x - y ^ N ∈ v.asIdeal ^ e) →
  KaehlerDifferential.D ℤ (𝓞 F) x = 0

end Arithmetic2.AllDegreesForm
