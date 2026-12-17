module
public import Proofs.Polynomial.PolyPrimeLog4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial NumberField IsDedekindDomain

section Field
variable {F : Type} [Field F] [NumberField F]

def finrankIdealLogDef_5 (g : (𝓞 F)[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

def mvpolyPolyFinsetDef_15 (g : (𝓞 F)[X]) : MvPolynomial (Fin 2) (𝓞 F) :=
  MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i)

end Field

def numberFieldPolyFinrankDef_53 (d n : ℕ) (δ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ g : (𝓞 F)[X], g.natDegree = n → (g.map (algebraMap (𝓞 F) F)).Separable → ∀ B : ℝ,
      (∀ i, aux_sym_5167.aux_sym_349.aux_sym_2211 (g.coeff i) ≤ B) → ∀ x : F, aeval x g ≠ 0 →
        ((n : ℝ) - 1 - δ) * aux_sym_4157.ht x ≤ finrankIdealLogDef_5 g x + ((n : ℝ) - 1 - δ) * A * (aux_sym_5167.aux_sym_349.aux_sym_7133 F + B)

def numberFieldPolyDef_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]), (mvpolyPolyFinsetDef_15 g).IsHomogeneous (g.natDegree + 1)

def AuxNs5890 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]), 1 ≤ g.natDegree → (g.map (algebraMap (𝓞 F) F)).Separable →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) (mvpolyPolyFinsetDef_15 g))

def AuxNs3739 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (B : ℝ), (∀ i, aux_sym_5167.aux_sym_349.aux_sym_2211 (g.coeff i) ≤ B) →
    ∀ c, aux_sym_5167.aux_sym_349.aux_sym_2211 ((mvpolyPolyFinsetDef_15 g).coeff c) ≤ B

def numberFieldPolyAevalDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (a b : 𝓞 F), b ≠ 0 →
    ((aux_sym_5167.AuxNs477.auxDef_426 (mvpolyPolyFinsetDef_15 g) a b : 𝓞 F) : F) = (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g

def AuxNs1444 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (a b : 𝓞 F), b ≠ 0 → aeval ((a : F) / b) g ≠ 0 →
    aux_sym_5167.AuxNs477.mvpolyFinrankIdealDef_2 (g.natDegree + 1) (mvpolyPolyFinsetDef_15 g) a b ≤ finrankIdealLogDef_5 g ((a : F) / b)

def AuxNs2570 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ (g : (𝓞 F)[X]) (x : F), 0 ≤ finrankIdealLogDef_5 g x) ∧ 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧
      ∀ x : F, ∃ a b : 𝓞 F, b ≠ 0 ∧ x = (a : F) / b

def AuxNs5443 : Prop :=
  ∀ (n : ℕ) (δ A : ℝ), 2 ≤ n → δ ≤ 1 → 0 ≤ A → polyLogCoeffDef n δ A →
    ∀ g : ℤ[X], g.natDegree = n → (g.map (Int.castRingHom ℚ)).Separable → ∀ B : ℝ,
      (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ a b : ℤ, IsCoprime a b → b * AuxNs3019.aux_decl_911 g a b ≠ 0 →
        Real.exp (-(((n : ℝ) - 1 - δ) * A * (1 + B))) * max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 1 - δ) ≤
          (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 g a b).natAbs : ℝ)

end aux_sym_5167.AuxNs6011
