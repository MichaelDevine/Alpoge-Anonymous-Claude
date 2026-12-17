module
public import Proofs.NumberField.NumberFieldPolyFinrank6

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField Real Polynomial aux_sym_4157

def polyCoeffDef_47 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * aux_decl_911 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ)

def polyCoeffDef_20 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → aux_decl_911 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (aux_sym_9553 (aux_decl_911 f a b).natAbs : ℝ)

def polyCoeffEvalDef_5 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
      |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (aux_sym_9553 (f.eval m).natAbs : ℝ)

def numberFieldPolyCoeffDef_7 (D C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
      numberFieldDef_147 F (1 / ((D f.natDegree H n : ℝ) + 1)) B →
        numberFieldDef_225 F (f.map (Int.castRingHom ℚ)) (1 / ((n : ℝ) + 1)) (B + C f.natDegree H n)

def polyCoeffDef_18 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    AuxNs36 (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1)) (fun L => (A f.natDegree H d n : ℝ) * (1 + L))

def polyCoeffDef_19 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    AuxNs36 (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1)) (fun L => L / d + (C f.natDegree H d n : ℝ))

def auxDef_289 (F : Type) [Field F] [NumberField F] (K : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * finrankIdealLogDef_6 x + K n

def numberFieldPolyCoeffDef (F : Type) [Field F] [NumberField F] (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    numberFieldDef_225 F (f.map (Int.castRingHom ℚ)) (1 / ((n : ℝ) + 1)) (C f.natDegree H n)

end AuxNs3019
