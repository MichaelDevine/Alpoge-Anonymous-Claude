module
public import Proofs.LinearRecurrence.ArtinGaloisNs2296CoreArithmeticNs3446

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset Real NumberField IsDedekindDomain Module AbcStatement Corollaries

def IsMvpolyPolyAbsLePred10 (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ e H : ℕ, CoreArithmeticNs3446 e H F → ∀ k : ℕ, 2 ≤ k → ∀ (a b : ℕ) (X : ℝ), (X₀ n e H k a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, IsPolynomialRingsLePred194 X (1 / ((a : ℝ) + 1)) lo hi →
        |(mvpolyPolyAbsDef_34 F k lo hi : ℝ) - mvpolyPolyMvpolyDef_222 F k * #(Icc lo hi)| ≤
          #(Icc lo hi) / ((b : ℝ) + 1)

def IsArtinGaloisEqPred244 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, IsSeparableCoeffNatDegLePred4 C → IsMvpolyPolyAbsLePred10 (linearRecurrenceDef_228 C)

def IsComputableEqPred90 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      linearRecurrenceDef_228 C x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)

def IsMvpolyPolyEqPred18 : Prop :=
  ∀ (n : ℕ) (P Q : MvPolynomial (Fin n) ℤ) (e₁ e₂ H₁ H₂ : ℕ), CoreArithmeticNs3446 e₁ H₁ P → CoreArithmeticNs3446 e₂ H₂ Q →
    CoreArithmeticNs3446 (e₁ + e₂) ((e₁ + 1) ^ n * H₁ * H₂) (P * Q)

def IsMvpolyPolyNeZeroPred46 : Prop :=
  ∀ (n : ℕ) (F A B : MvPolynomial (Fin n) ℤ) (e H : ℕ), F = A * B → F ≠ 0 → CoreArithmeticNs3446 e H F →
    CoreArithmeticNs3446 e (linearRecurrenceDef_226 n e H) A

def IsMvpolyPolyExistsPred200 : Prop :=
  ∀ (n : ℕ) (A B : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), IsMvpolyPolyMvpolyDvdPred2 ![A, B] →
    CoreArithmeticNs3446 e H A → CoreArithmeticNs3446 e H B →
      ∃ (α β : MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        α * A + β * B = MvPolynomial.rename Fin.succ R ∧
        CoreArithmeticNs3446 (linearRecurrenceDef_28 e) (linearRecurrenceDef_182 n e H) R

def IsArtinGaloisEqPred1214 : Prop := IsMvpolyPolyEqPred18 → IsMvpolyPolyExistsPred200

def IsMvpolyPolySumExistsPred28 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), IsMvpolyPolyMvpolyDvdPred2 G →
    (∀ i, CoreArithmeticNs3446 e H (G i)) →
      ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        ∑ i, u i * G i = MvPolynomial.rename Fin.succ R ∧
        CoreArithmeticNs3446 (absDef_578 s e) (absDef_360 s n e H) R

def IsArtinGaloisEqPred848 : Prop :=
  IsMvpolyPolyEqPred18 → IsMvpolyPolyNeZeroPred46 → IsMvpolyPolyExistsPred200 → IsMvpolyPolySumExistsPred28

open scoped Classical in
def IsMvpolyPolyPrimeNeZeroPred12 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (e : ℕ), R ≠ 0 → R.totalDegree ≤ e →
    (∀ (p : ℕ) (lo hi : Fin n → ℤ), p.Prime → R.map (Int.castRingHom (ZMod p)) ≠ 0 →
      (∀ i, (p : ℝ) ≤ ((hi i - lo i : ℤ) : ℝ)) →
        (#{y ∈ Icc lo hi | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤
          linearRecurrenceDef_72 n e * #(Icc lo hi) / p) ∧
    (∀ (lo hi : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((hi i - lo i : ℤ) : ℝ)) →
      (#{y ∈ Icc lo hi | MvPolynomial.eval y R = 0} : ℝ) ≤ linearRecurrenceDef_72 n e * #(Icc lo hi) / L)

open scoped Classical in
def IsMvpolyPolyPrimeExistsPred34 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (G : MvPolynomial (Fin (n + 1)) ℤ) (E IsCombinatoricsGraphPropPred20 e : ℕ),
    R ≠ 0 → CoreArithmeticNs3446 E IsCombinatoricsGraphPropPred20 R → G.totalDegree ≤ e → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ,
      (absDef_266 n E IsCombinatoricsGraphPropPred20 a z : ℝ) ≤ X → ∀ lo hi : Fin (n + 1) → ℤ,
        IsPolynomialRingsLePred194 X (1 / ((a : ℝ) + 1)) lo hi →
          (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
              (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R ∧
              (∃ j, ¬ (p : ℤ) ∣
                MvPolynomial.eval (Fin.tail x) ((MvPolynomial.finSuccEquiv ℤ n G).coeff j)) ∧
              (p : ℤ) ∣ MvPolynomial.eval x G} : ℝ) ≤
            linearRecurrenceDef_138 n E IsCombinatoricsGraphPropPred20 e a / z * #(Icc lo hi)

def IsArtinGaloisEqPred1628 : Prop := IsMvpolyPolyPrimeNeZeroPred12 → IsMvpolyPolyPrimeExistsPred34

def IsArtinGaloisPropPred122 (n : ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ)
    (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ) (e H : ℕ), IsMvpolyPolyMvpolyDvdPred2 G →
    (∀ i, CoreArithmeticNs3446 e H (G i)) → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ, (X₀ s e H a z : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, IsPolynomialRingsLePred194 X (1 / ((a : ℝ) + 1)) lo hi →
        (mvpolyPolyDef_798 G z lo hi : ℝ) ≤ (C s e H a : ℝ) / z * #(Icc lo hi)

def IsArtinGaloisEqPred246 : Prop :=
  ∀ n, IsArtinGaloisPropPred122 n (absDef_416 n) (absDef_556 n)

def IsArtinGaloisEqPred766 : Prop :=
  IsArtinGaloisPropPred122 0 (absDef_416 0) (absDef_556 0)

def IsArtinGaloisEqPred358 : Prop :=
  ∀ n, IsArtinGaloisPropPred122 n (absDef_416 n) (absDef_556 n) →
    IsArtinGaloisPropPred122 (n + 1) (absDef_416 (n + 1)) (absDef_556 (n + 1))

def IsArtinGaloisEqPred774 : Prop :=
  IsMvpolyPolySumExistsPred28 → IsMvpolyPolyPrimeExistsPred34 → IsArtinGaloisEqPred358

def IsMvpolyPolyExistsPred68 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F.map (Int.castRingHom ℚ)) → CoreArithmeticNs3446 e H F →
      ∃ (c : MvPolynomial (Fin n) ℤ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ),
        F = MvPolynomial.rename Fin.succ c * F₁ ∧ Squarefree (c.map (Int.castRingHom ℚ)) ∧
        Squarefree (F₁.map (Int.castRingHom ℚ)) ∧
        IsMvpolyPolyMvpolyDvdPred2 ![MvPolynomial.rename Fin.succ c, F₁] ∧
        (∀ q : MvPolynomial (Fin n) ℚ,
          MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) ∧
        CoreArithmeticNs3446 e (linearRecurrenceDef_226 (n + 1) e H) c ∧ CoreArithmeticNs3446 e (linearRecurrenceDef_226 (n + 1) e H) F₁

def IsArtinGaloisEqPred1864 : Prop := IsMvpolyPolyNeZeroPred46 → IsMvpolyPolyExistsPred68

def IsMvpolyPolyDerivExistsPred18 : Prop :=
  ∀ (n : ℕ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F₁.map (Int.castRingHom ℚ)) →
    (∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) → CoreArithmeticNs3446 e H F₁ →
    ∃ (U V : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      U * MvPolynomial.finSuccEquiv ℤ n F₁ + V * derivative (MvPolynomial.finSuccEquiv ℤ n F₁) =
        Polynomial.C D ∧
      IsMvpolyPolyMvpolyDvdPred2 ![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] ∧
      CoreArithmeticNs3446 (linearRecurrenceDef_164 e) (absDef_102 n e H) ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)

def IsArtinGaloisEqPred1886 : Prop := IsMvpolyPolyEqPred18 → IsMvpolyPolyDerivExistsPred18

def IsPrimeSpectrumIdealDiscrExistsPred (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s J : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = s →
    ∀ (x : K) (I : Finset ℕ) (P : ℝ), (J : ℝ) < P → I ⊆ range J → (∀ i < J, x ≠ (i : K)) →
      (∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) →
      (#I : ℝ) * log P / s ≤
        3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + linearRecurrenceDef_46 C s J

def IsArtinGaloisEqPred178 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, IsSeparableCoeffNatDegLePred4 C → IsPrimeSpectrumIdealDiscrExistsPred C

def IsCoeffNatDegAbsNeZeroPred4 : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      ht α ≤ linearRecurrenceDef_232 r A * log X

def IsDiscrCoeffNatDegNeZeroPred2 : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      IntermediateField.adjoin ℚ {α} = ⊤ → log |(discr K : ℝ)| ≤ linearRecurrenceDef_152 r A * log X

open scoped Classical in
def IsPolyDerivPrimeExistsPred8 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a J : ℕ) (X : ℝ), (sumDef_258 C r a J : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D m : ℤ), f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) →
      u * f + v * derivative f = Polynomial.C D → |(m : ℝ)| ≤ 2 * X →
      (∀ i < J, f.eval (m + i) ≠ 0) →
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ X ^ (1 / ((a : ℝ) + 1) / 2) < p ∧
          ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + i)} ≤ linearRecurrenceDef_208 r A a

def IsArtinGaloisEqPred310 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, PolyPrimeSpectrumIdealStruct2 → IsPrimeSpectrumIdealPrimeExistsPred → IsPrimeSpectrumIdealDiscrExistsPred C →
    IsCoeffNatDegAbsNeZeroPred4 → IsDiscrCoeffNatDegNeZeroPred2 → IsPolyDerivPrimeExistsPred8 C

open scoped Classical in
def IsPolyDerivPrimeExistsPred4 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a b z : ℕ), linearRecurrenceDef_214 r b ≤ z → ∀ X : ℝ,
    (absDef_404 C r A a b z : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D t₀ : ℤ) (H : ℕ), f ≠ 0 → f.natDegree ≤ r →
      (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → u * f + v * derivative f = Polynomial.C D →
      -X ≤ (t₀ : ℝ) → (t₀ : ℝ) + H ≤ X → X ^ (1 / ((a : ℝ) + 1)) ≤ H →
        (#{m ∈ Ioc t₀ (t₀ + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ H / ((b : ℝ) + 1)

def IsArtinGaloisEqPred704 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, IsPolyDerivPrimeExistsPred2 → IsAbsLePred12 →
    IsPolyDerivPrimeExistsPred8 C → IsPolyDerivPrimeExistsPred4 C

def IsMvpolyPolyLePred52 (n : ℕ) (z₀ X₀ : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) → ∀ e H : ℕ,
    CoreArithmeticNs3446 e H F → ∀ (a b : ℕ) (X : ℝ), (X₀ e H a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, IsPolynomialRingsLePred194 X (1 / ((a : ℝ) + 1)) lo hi →
        (cardDef_46 F (z₀ e H a b) lo hi : ℝ) ≤ #(Icc lo hi) / ((b : ℝ) + 1)

def IsArtinGaloisEqPred262 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, IsSeparableCoeffNatDegLePred4 C →
    ∀ n, IsMvpolyPolyLePred52 n (polynomialRingsDef_120 n) (absDef_212 C n)

def IsArtinGaloisEqPred520 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, IsMvpolyPolyLePred52 0 (polynomialRingsDef_120 0) (absDef_212 C 0)

def IsArtinGaloisEqPred362 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n, IsMvpolyPolyLePred52 n (polynomialRingsDef_120 n) (absDef_212 C n) →
    IsMvpolyPolyLePred52 (n + 1) (polynomialRingsDef_120 (n + 1)) (absDef_212 C (n + 1))

def IsArtinGaloisEqPred176 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, IsArtinGaloisEqPred246 → IsPolyDerivPrimeExistsPred4 C →
    IsMvpolyPolyExistsPred68 → IsMvpolyPolyDerivExistsPred18 → IsArtinGaloisEqPred362 C

def IsMvpolyPolyLePred42 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) (δ η X₁ : ℝ), 2 ≤ k → 0 < η → η ≤ 1 →
    (∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, IsPolynomialRingsLePred194 X η lo hi →
      (cardDef_46 F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) →
    0 ≤ mvpolyPolyPrimeDef_22 F k z - mvpolyPolyMvpolyDef_222 F k ∧
      mvpolyPolyPrimeDef_22 F k z - mvpolyPolyMvpolyDef_222 F k ≤ δ

def IsArtinGaloisEqPred720 : Prop :=
  IsMvpolyPolyPrimeMemPred2 → IsCardAbsIffPred6 → IsMvpolyPolyLePred42 → IsArtinGaloisEqPred262 →
    IsArtinGaloisEqPred244

end Corollaries.ArtinGaloisNs2296
