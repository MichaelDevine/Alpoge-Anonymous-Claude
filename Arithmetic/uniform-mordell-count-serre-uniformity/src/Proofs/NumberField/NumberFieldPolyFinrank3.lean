module
public import Proofs.NumberField.NumberFieldFinrankIdeal6

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

def logSumDef_13 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def numberFieldDef_225 (F : Type) [Field F] [NumberField F] (f : ℚ[X]) (ε C : ℝ) : Prop :=
  ∀ x : F, aeval x f ≠ 0 → ((f.natDegree : ℝ) - 1 - ε) * ht x ≤ logSumDef_13 f x + C

def AuxNs36 (f : ℚ[X]) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → numberFieldDef_225 F f ε (err (log |(discr F : ℝ)|))

def polyDef_44 : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, AuxNs36 f d ε (fun L => A * (1 + L))

def auxDef_11699 : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, AuxNs36 f d ε (fun L => L / d + C)

def numberFieldDef_136 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + ε) * finrankIdealLogDef_6 x + C

def numberFieldPolyDef_4 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ ε > (0 : ℝ), ∃ C : ℝ, numberFieldDef_225 F f ε C

def aux_decl_911 (f : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * b ^ (f.natDegree - i)

def auxDef_917 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    b * aux_decl_911 f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ)

end AuxNs3019
