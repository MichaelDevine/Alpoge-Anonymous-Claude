module
public import Proofs.MvPolynomial.MvpolyPolyFinset20

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset Real NumberField IsDedekindDomain Module aux_sym_4157 AuxNs3019

def mvpolyDef_278 (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ e H : ℕ, AuxNs5898 e H F → ∀ k : ℕ, 2 ≤ k → ∀ (a b : ℕ) (X : ℝ), (X₀ n e H k a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, auxDef_13122 X (1 / ((a : ℝ) + 1)) lo hi →
        |(mvpolyEvalDef_34 F k lo hi : ℝ) - mvpolyIInfDef F k * #(Icc lo hi)| ≤
          #(Icc lo hi) / ((b : ℝ) + 1)

def auxDef_1779 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, polyCoeffDef_11 C → mvpolyDef_278 (auxDef_13405 C)

def computableDef_107 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      auxDef_13405 C x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)

def mvpolyDef_32 : Prop :=
  ∀ (n : ℕ) (P Q : MvPolynomial (Fin n) ℤ) (e₁ e₂ H₁ H₂ : ℕ), AuxNs5898 e₁ H₁ P → AuxNs5898 e₂ H₂ Q →
    AuxNs5898 (e₁ + e₂) ((e₁ + 1) ^ n * H₁ * H₂) (P * Q)

def mvpolyDef_294 : Prop :=
  ∀ (n : ℕ) (F A B : MvPolynomial (Fin n) ℤ) (e H : ℕ), F = A * B → F ≠ 0 → AuxNs5898 e H F →
    AuxNs5898 e (auxDef_13239 n e H) A

def mvpolyDef_227 : Prop :=
  ∀ (n : ℕ) (A B : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), mvpolyDef_160 ![A, B] →
    AuxNs5898 e H A → AuxNs5898 e H B →
      ∃ (α β : MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        α * A + β * B = MvPolynomial.rename Fin.succ R ∧
        AuxNs5898 (auxDef_2175 e) (auxDef_10940 n e H) R

def auxDef_7931 : Prop := mvpolyDef_32 → mvpolyDef_227

def mvpolySumDef_49 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), mvpolyDef_160 G →
    (∀ i, AuxNs5898 e H (G i)) →
      ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        ∑ i, u i * G i = MvPolynomial.rename Fin.succ R ∧
        AuxNs5898 (auxDef_14080 s e) (auxDef_8718 s n e H) R

def auxDef_5241 : Prop :=
  mvpolyDef_32 → mvpolyDef_294 → mvpolyDef_227 → mvpolySumDef_49

open scoped Classical in
def mvpolyZmodPrimeDef_3 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (e : ℕ), R ≠ 0 → R.totalDegree ≤ e →
    (∀ (p : ℕ) (lo hi : Fin n → ℤ), p.Prime → R.map (Int.castRingHom (ZMod p)) ≠ 0 →
      (∀ i, (p : ℝ) ≤ ((hi i - lo i : ℤ) : ℝ)) →
        (#{y ∈ Icc lo hi | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤
          auxDef_4184 n e * #(Icc lo hi) / p) ∧
    (∀ (lo hi : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((hi i - lo i : ℤ) : ℝ)) →
      (#{y ∈ Icc lo hi | MvPolynomial.eval y R = 0} : ℝ) ≤ auxDef_4184 n e * #(Icc lo hi) / L)

open scoped Classical in
def mvpolyPrimeCoeffDef_9 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (G : MvPolynomial (Fin (n + 1)) ℤ) (E aux_sym_7051 e : ℕ),
    R ≠ 0 → AuxNs5898 E aux_sym_7051 R → G.totalDegree ≤ e → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ,
      (auxDef_6288 n E aux_sym_7051 a z : ℝ) ≤ X → ∀ lo hi : Fin (n + 1) → ℤ,
        auxDef_13122 X (1 / ((a : ℝ) + 1)) lo hi →
          (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
              (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R ∧
              (∃ j, ¬ (p : ℤ) ∣
                MvPolynomial.eval (Fin.tail x) ((MvPolynomial.finSuccEquiv ℤ n G).coeff j)) ∧
              (p : ℤ) ∣ MvPolynomial.eval x G} : ℝ) ≤
            auxDef_8162 n E aux_sym_7051 e a / z * #(Icc lo hi)

def auxDef_10382 : Prop := mvpolyZmodPrimeDef_3 → mvpolyPrimeCoeffDef_9

def mvpolyDef_258 (n : ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ)
    (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ) (e H : ℕ), mvpolyDef_160 G →
    (∀ i, AuxNs5898 e H (G i)) → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ, (X₀ s e H a z : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, auxDef_13122 X (1 / ((a : ℝ) + 1)) lo hi →
        (aux_sym_5866 G z lo hi : ℝ) ≤ (C s e H a : ℝ) / z * #(Icc lo hi)

def auxDef_1796 : Prop :=
  ∀ n, mvpolyDef_258 n (auxDef_10225 n) (auxDef_13697 n)

def auxDef_4695 : Prop :=
  mvpolyDef_258 0 (auxDef_10225 0) (auxDef_13697 0)

def auxDef_2398 : Prop :=
  ∀ n, mvpolyDef_258 n (auxDef_10225 n) (auxDef_13697 n) →
    mvpolyDef_258 (n + 1) (auxDef_10225 (n + 1)) (auxDef_13697 (n + 1))

def auxDef_4716 : Prop :=
  mvpolySumDef_49 → mvpolyPrimeCoeffDef_9 → auxDef_2398

def mvpolyDef_75 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F.map (Int.castRingHom ℚ)) → AuxNs5898 e H F →
      ∃ (c : MvPolynomial (Fin n) ℤ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ),
        F = MvPolynomial.rename Fin.succ c * F₁ ∧ Squarefree (c.map (Int.castRingHom ℚ)) ∧
        Squarefree (F₁.map (Int.castRingHom ℚ)) ∧
        mvpolyDef_160 ![MvPolynomial.rename Fin.succ c, F₁] ∧
        (∀ q : MvPolynomial (Fin n) ℚ,
          MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) ∧
        AuxNs5898 e (auxDef_13239 (n + 1) e H) c ∧ AuxNs5898 e (auxDef_13239 (n + 1) e H) F₁

def auxDef_11874 : Prop := mvpolyDef_294 → mvpolyDef_75

def mvpolyPolyDef_18 : Prop :=
  ∀ (n : ℕ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F₁.map (Int.castRingHom ℚ)) →
    (∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) → AuxNs5898 e H F₁ →
    ∃ (U V : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      U * MvPolynomial.finSuccEquiv ℤ n F₁ + V * derivative (MvPolynomial.finSuccEquiv ℤ n F₁) =
        Polynomial.C D ∧
      mvpolyDef_160 ![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] ∧
      AuxNs5898 (auxDef_10125 e) (auxDef_2278 n e H) ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)

def auxDef_11954 : Prop := mvpolyDef_32 → mvpolyPolyDef_18

def numberFieldFinrankPrimeDef_2 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s J : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = s →
    ∀ (x : K) (I : Finset ℕ) (P : ℝ), (J : ℝ) < P → I ⊆ range J → (∀ i < J, x ≠ (i : K)) →
      (∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) →
      (#I : ℝ) * log P / s ≤
        3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + auxDef_3205 C s J

def auxDef_1417 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, polyCoeffDef_11 C → numberFieldFinrankPrimeDef_2 C

def numberFieldPolyLogDef_8 : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      ht α ≤ auxDef_13550 r A * log X

def intermediateFieldNumberFieldPolyDef_5 : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      IntermediateField.adjoin ℚ {α} = ⊤ → log |(discr K : ℝ)| ≤ auxDef_9011 r A * log X

open scoped Classical in
def polyPrimeCoeffDef_4 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a J : ℕ) (X : ℝ), (aux_sym_4215 C r a J : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D m : ℤ), f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) →
      u * f + v * derivative f = Polynomial.C D → |(m : ℝ)| ≤ 2 * X →
      (∀ i < J, f.eval (m + i) ≠ 0) →
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ X ^ (1 / ((a : ℝ) + 1) / 2) < p ∧
          ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + i)} ≤ auxDef_12113 r A a

def auxDef_2132 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, numberFieldPolyPrimeDef_3 → numberFieldPolyPrimeDef → numberFieldFinrankPrimeDef_2 C →
    numberFieldPolyLogDef_8 → intermediateFieldNumberFieldPolyDef_5 → polyPrimeCoeffDef_4 C

open scoped Classical in
def polyPrimeCoeffDef_3 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a b z : ℕ), auxDef_12503 r b ≤ z → ∀ X : ℝ,
    (auxDef_9796 C r A a b z : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D t₀ : ℤ) (H : ℕ), f ≠ 0 → f.natDegree ≤ r →
      (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → u * f + v * derivative f = Polynomial.C D →
      -X ≤ (t₀ : ℝ) → (t₀ : ℝ) + H ≤ X → X ^ (1 / ((a : ℝ) + 1)) ≤ H →
        (#{m ∈ Ioc t₀ (t₀ + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ H / ((b : ℝ) + 1)

def auxDef_4364 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, polyPrimeEvalDef_5 → finsetDef_18 →
    polyPrimeCoeffDef_4 C → polyPrimeCoeffDef_3 C

def mvpolyDef_225 (n : ℕ) (z₀ X₀ : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) → ∀ e H : ℕ,
    AuxNs5898 e H F → ∀ (a b : ℕ) (X : ℝ), (X₀ e H a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, auxDef_13122 X (1 / ((a : ℝ) + 1)) lo hi →
        (aux_sym_4560 F (z₀ e H a b) lo hi : ℝ) ≤ #(Icc lo hi) / ((b : ℝ) + 1)

def auxDef_1870 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, polyCoeffDef_11 C →
    ∀ n, mvpolyDef_225 n (auxDef_1188 n) (auxDef_4746 C n)

def auxDef_3236 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, mvpolyDef_225 0 (auxDef_1188 0) (auxDef_4746 C 0)

def auxDef_2404 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n, mvpolyDef_225 n (auxDef_1188 n) (auxDef_4746 C n) →
    mvpolyDef_225 (n + 1) (auxDef_1188 (n + 1)) (auxDef_4746 C (n + 1))

def auxDef_1395 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, auxDef_1796 → polyPrimeCoeffDef_3 C →
    mvpolyDef_75 → mvpolyPolyDef_18 → auxDef_2404 C

def mvpolyDef_201 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) (δ η X₁ : ℝ), 2 ≤ k → 0 < η → η ≤ 1 →
    (∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, auxDef_13122 X η lo hi →
      (aux_sym_4560 F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) →
    0 ≤ mvpolyPrimeProdDef F k z - mvpolyIInfDef F k ∧
      mvpolyPrimeProdDef F k z - mvpolyIInfDef F k ≤ δ

def auxDef_4432 : Prop :=
  mvpolyPrimeEvalDef_5 → auxDef_13074 → mvpolyDef_201 → auxDef_1870 →
    auxDef_1779

end AuxNs3019.AuxNs5030
