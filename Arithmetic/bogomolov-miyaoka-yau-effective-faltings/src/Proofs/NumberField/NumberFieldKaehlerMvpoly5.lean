import Proofs.NumberField.NumberFieldPlaceMatrix11

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField MvPolynomial Module IsDedekindDomain

def auxDef_11231 {R : Type} [CommRing R] (m : ℕ) (z : R) : Prop :=
  ∀ (r : ℕ) (s : Fin r → R), Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P) →
    ∃ P : MvPolynomial (Fin r) ℤ, ∀ μ : Fin r →₀ ℕ, μ.degree < m →
      (aeval (fun i => (C (s i) + X i : MvPolynomial (Fin r) R)) P).coeff μ = (C z : MvPolynomial (Fin r) R).coeff μ

def numberFieldFinrankLogDef_47 (m : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  40 * m ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + numberFieldFinrankLogDef_102 F)

def numberFieldIdealDef_3 (F : Type) [Field F] [NumberField F] : Ideal (𝓞 F) :=
  differentIdeal ℤ (𝓞 F) * (differentIdeal ℤ (𝓞 F)).radical

def auxDef_5163 : Prop := ∀ (R : Type) [CommRing R] (m : ℕ), (∀ c : ℤ, auxDef_11231 m (c : R)) ∧
  (∀ x y : R, auxDef_11231 m x → auxDef_11231 m y → auxDef_11231 m (x + y) ∧ auxDef_11231 m (x - y) ∧ auxDef_11231 m (x * y)) ∧
  ∀ (m' : ℕ) (x : R), m' ≤ m → auxDef_11231 m x → auxDef_11231 m' x

def numberFieldKaehlerDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  δ • KaehlerDifferential.D ℤ (𝓞 F) x = 0

def numberFieldDef_59 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  auxDef_11231 m (δ ^ m ^ 3 * x)

def AuxNs4999 : Prop := ∀ (R : Type) [CommRing R] (x : R), KaehlerDifferential.D ℤ R x = 0 → auxDef_11231 2 x

def AuxNs2682 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F),
  (∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ numberFieldIdealDef_3 F → ¬ v.asIdeal ^ (e + 1) ∣ numberFieldIdealDef_3 F →
    ∃ (y : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ (e - 1) ∧ 0 < N ∧ x - y ^ N ∈ v.asIdeal ^ e) →
  KaehlerDifferential.D ℤ (𝓞 F) x = 0

end aux_sym_5167.aux_sym_10058
