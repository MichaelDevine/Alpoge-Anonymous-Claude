module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom41

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset Real Filter NumberField IsDedekindDomain Module aux_sym_4157

def mvpolyDef_160 {n s : ℕ} (G : Fin s → MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ q : MvPolynomial (Fin n) ℚ, (∀ i, q ∣ (G i).map (Int.castRingHom ℚ)) → IsUnit q

open scoped Classical in
def aux_sym_5866 {n s : ℕ} (G : Fin s → MvPolynomial (Fin n) ℤ) (z : ℕ)
    (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)}

def mvpolyDef_109 (n : ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ), mvpolyDef_160 G →
    ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ z : ℕ, 1 ≤ z → ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin n → ℤ,
      auxDef_13122 X η a b → (aux_sym_5866 G z a b : ℝ) ≤ C / z * #(Icc a b)

def auxDef_13134 : Prop := ∀ n, mvpolyDef_109 n

open scoped Classical in
def mvpolyZmodPrimeDef_2 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 → ∃ C : ℝ,
    (∀ (p : ℕ) (a b : Fin n → ℤ), p.Prime → R.map (Int.castRingHom (ZMod p)) ≠ 0 →
      (∀ i, (p : ℝ) ≤ ((b i - a i : ℤ) : ℝ)) →
        (#{y ∈ Icc a b | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤ C * #(Icc a b) / p) ∧
    (∀ (a b : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) →
      (#{y ∈ Icc a b | MvPolynomial.eval y R = 0} : ℝ) ≤ C * #(Icc a b) / L)

def mvpolySumDef_9 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), mvpolyDef_160 G →
    ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ),
      R ≠ 0 ∧ ∑ i, u i * G i = MvPolynomial.rename Fin.succ R

open scoped Classical in
def mvpolyPrimeCoeffDef_5 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (G : MvPolynomial (Fin (n + 1)) ℤ), R ≠ 0 →
    ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ z : ℕ, 1 ≤ z → ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin (n + 1) → ℤ,
      auxDef_13122 X η a b →
        (#{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧
            (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R ∧
            (∃ j, ¬ (p : ℤ) ∣
              MvPolynomial.eval (Fin.tail x) ((MvPolynomial.finSuccEquiv ℤ n G).coeff j)) ∧
            (p : ℤ) ∣ MvPolynomial.eval x G} : ℝ) ≤ C / z * #(Icc a b)

def auxDef_8834 : Prop := mvpolyZmodPrimeDef_2 → mvpolyPrimeCoeffDef_5

def auxDef_13486 : Prop :=
  ∀ n, mvpolyDef_109 n → mvpolyDef_109 (n + 1)

def auxDef_4439 : Prop :=
  mvpolySumDef_9 → mvpolyPrimeCoeffDef_5 → auxDef_13486

def auxDef_7106 : Prop := auxDef_13486 → auxDef_13134

def numberFieldPolyPrimeDef_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (α : K) (f u v : ℤ[X]) (D m : ℤ) (p : ℕ), p.Prime →
    aeval α f = 0 → u * f + v * derivative f = Polynomial.C D →
    ¬ (p : ℤ) ∣ D * f.leadingCoeff → (p : ℤ) ^ 2 ∣ f.eval m →
      ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → w.valuation K (α - m) < 1 →
        w.valuation K (α - m) ≤ WithZero.exp (-2)

def numberFieldPolyPrimeDef : Prop :=
  ∀ (f : ℤ[X]) (m : ℤ) (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ f.leadingCoeff → (p : ℤ) ∣ f.eval m →
    f.eval m ≠ 0 → ∃ g : ℚ[X], g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom ℚ) ∧
      ∀ (K : Type) [Field K] [NumberField K] (α : K), aeval α g = 0 →
        ∃ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (α - m) < 1

def numberFieldFinrankPrimeDef_13 : Prop :=
  ∀ (s J : ℕ), ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = s →
    ∀ (x : K) (I : Finset ℕ) (P : ℝ), (J : ℝ) < P → I ⊆ range J → (∀ i < J, x ≠ (i : K)) →
      (∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) →
      (#I : ℝ) * log P / s ≤ 3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + C

def auxDef_9562 : Prop := auxDef_11699 → numberFieldFinrankPrimeDef_13

def numberFieldPolyCoeffDef_3 : Prop :=
  ∀ (r : ℕ) (A : ℝ), ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      ht α ≤ c * log X

def intermediateFieldNumberFieldPolyDef_4 : Prop :=
  ∀ (r : ℕ) (A : ℝ), ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      IntermediateField.adjoin ℚ {α} = ⊤ → log |(discr K : ℝ)| ≤ c * log X

open scoped Classical in
def polyPrimeCoeffDef_6 : Prop :=
  ∀ (r : ℕ) (A η : ℝ), 0 < η → ∃ j₀ : ℕ, ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X ≥ X₀,
    ∀ (f u v : ℤ[X]) (D m : ℤ), f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) →
      u * f + v * derivative f = Polynomial.C D → |(m : ℝ)| ≤ 2 * X →
      (∀ i < J, f.eval (m + i) ≠ 0) →
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + i)} ≤ j₀

def auxDef_3485 : Prop :=
  numberFieldPolyPrimeDef_3 → numberFieldPolyPrimeDef → numberFieldFinrankPrimeDef_13 → numberFieldPolyCoeffDef_3 →
    intermediateFieldNumberFieldPolyDef_4 → polyPrimeCoeffDef_6

open scoped Classical in
def polyPrimeCoeffDef_8 : Prop :=
  ∀ (r : ℕ) (A η δ : ℝ), 0 < η → 0 < δ → ∃ z₀ : ℕ, ∀ z ≥ z₀, ∃ X₀ : ℝ, ∀ X ≥ X₀,
    ∀ (f u v : ℤ[X]) (D a : ℤ) (H : ℕ), f ≠ 0 → f.natDegree ≤ r →
      (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → u * f + v * derivative f = Polynomial.C D →
      -X ≤ (a : ℝ) → (a : ℝ) + H ≤ X → X ^ η ≤ H →
        (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ δ * H

def auxDef_11185 : Prop :=
  polyPrimeEvalDef_5 → finsetDef_18 → polyPrimeCoeffDef_6 → polyPrimeCoeffDef_8

def mvpolyDef_150 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∃ (c : MvPolynomial (Fin n) ℤ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ),
      F = MvPolynomial.rename Fin.succ c * F₁ ∧ Squarefree (c.map (Int.castRingHom ℚ)) ∧
      Squarefree (F₁.map (Int.castRingHom ℚ)) ∧
      mvpolyDef_160 ![MvPolynomial.rename Fin.succ c, F₁] ∧
      ∀ q : MvPolynomial (Fin n) ℚ,
        MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q

def mvpolyPolyDef_4 : Prop :=
  ∀ (n : ℕ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (F₁.map (Int.castRingHom ℚ)) →
    (∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) →
    ∃ (U V : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      U * MvPolynomial.finSuccEquiv ℤ n F₁ + V * derivative (MvPolynomial.finSuccEquiv ℤ n F₁) =
        Polynomial.C D ∧
      mvpolyDef_160 ![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁]

def auxDef_4359 : Prop := polyAlgHomDef_19 → mvpolyPolyDef_4

def mvpolyDef_55 (n : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin n) ℤ, Squarefree (F.map (Int.castRingHom ℚ)) → mvpolyDef_279 F

def auxDef_7812 : Prop := ∀ n, mvpolyDef_55 n → mvpolyDef_55 (n + 1)

def auxDef_7550 : Prop :=
  auxDef_13134 → polyPrimeCoeffDef_8 → mvpolyDef_150 → mvpolyPolyDef_4 →
    auxDef_7812

def auxDef_10594 : Prop := ∀ n, mvpolyDef_55 n

def auxDef_1644 : Prop := auxDef_7812 → auxDef_10594

def auxDef_13008 : Prop := mvpolyDef_236 → auxDef_10594 → mvpolyDef_345

end AuxNs3019.AuxNs5030
