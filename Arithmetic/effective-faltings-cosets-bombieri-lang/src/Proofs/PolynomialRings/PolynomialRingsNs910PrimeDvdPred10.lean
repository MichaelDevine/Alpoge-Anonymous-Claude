module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumIdeal

@[expose] public section

noncomputable section

open scoped Classical

namespace Corollaries.PolynomialRingsNs910

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement Filter Topology

def IsPrimeDvdPred10 (k : ℕ) (v : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ k ∣ v)

def cardDef_90 (f : ℤ[X]) (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ)).card

def polynomialRingsDef_372 (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (cardDef_90 f (p ^ k) : ℝ) / ((p : ℝ) ^ k)

def primeProdDef_8 (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, polynomialRingsDef_372 f k p

def polynomialRingsDef_606 (f : ℤ[X]) (k : ℕ) : ℝ := ⨅ z : ℕ, primeProdDef_8 f k z

def cardDef_26 (f : ℤ[X]) (k : ℕ) (X h : ℝ) : ℕ :=
  ((Finset.Ioc ⌊X⌋ ⌊X + h⌋).filter fun m : ℤ => IsPrimeDvdPred10 k (f.eval m)).card

def IsCombinatoricsGraphIffPred20 {n : ℕ} (a b : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (a i) (b i)

def IsPolynomialRingsLePred194 {n : ℕ} (X η : ℝ) (a b : Fin n → ℤ) : Prop :=
  ∀ i, -X ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ X ∧ X ^ η ≤ ((b i - a i + 1 : ℤ) : ℝ)

def mvpolyPolyDef_1214 (n q : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) q

def abelianHeightsDef_528 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℕ) : ℕ :=
  ((mvpolyPolyDef_1214 n q).filter fun x => (q : ℤ) ∣ MvPolynomial.eval x F).card

def polynomialRingsDef_60 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) : ℝ :=
  1 - (abelianHeightsDef_528 F (p ^ k) : ℝ) / ((p : ℝ) ^ k) ^ n

def mvpolyPolyPrimeDef_32 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, polynomialRingsDef_60 F k p

def mvpolyPolyMvpolyDef_252 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : ℝ := ⨅ z : ℕ, mvpolyPolyPrimeDef_32 F k z

def mvpolyPolyCardDef_20 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k : ℕ) (a b : Fin n → ℤ) : ℕ :=
  ((IsCombinatoricsGraphIffPred20 a b).filter fun x => IsPrimeDvdPred10 k (MvPolynomial.eval x F)).card

def IsSeparableAbsExistsPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k → ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ),
    ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
      |(cardDef_26 f k X h : ℝ) - polynomialRingsDef_606 f k * h| ≤ δ * h

def IsPolynomialRingsEqPred838 : Prop := IsCoprimeSeparableNatDegExistsPred → IsSeparableAbsExistsPred

def IsPrimeSeparableIffPred2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < polynomialRingsDef_606 f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ ((p : ℤ) ^ k ∣ f.eval m))

def IsPrimeSeparableAbsExistsPred2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ ((p : ℤ) ^ k ∣ f.eval m)) → {m : ℤ | IsPrimeDvdPred10 k (f.eval m)}.Infinite

def IsPolynomialRingsEqPred1426 : Prop := IsCoprimeSeparableNatDegExistsPred → IsPrimeSeparableAbsExistsPred2

def IsCardAbsExistsPred : Prop :=
  ∀ η > (0 : ℝ), η ≤ 1 → ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    |(((Finset.Ioc ⌊X⌋ ⌊X + X ^ η⌋).filter fun m : ℤ => Squarefree m).card : ℝ) - 6 / π ^ 2 * X ^ η|
      ≤ δ * X ^ η

def IsPolynomialRingsEqPred1162 : Prop := IsCoprimeSeparableNatDegExistsPred → IsCardAbsExistsPred

def IsPolynomialRingsExistsPred474 : Prop :=
  ∀ η > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ m : ℤ, X < m ∧ (m : ℝ) ≤ X + X ^ η ∧ Squarefree m

def IsPolynomialRingsEqPred190 : Prop := IsCoprimeSeparableNatDegExistsPred → IsPolynomialRingsExistsPred474

def IsMvpolyPolyCardExistsPred46 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ k : ℕ, 2 ≤ k → ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ,
      IsPolynomialRingsLePred194 X η a b →
        |(mvpolyPolyCardDef_20 F k a b : ℝ) - mvpolyPolyMvpolyDef_252 F k * (IsCombinatoricsGraphIffPred20 a b).card| ≤ δ * (IsCombinatoricsGraphIffPred20 a b).card

def IsMvpolyPolyEqPred88 : Prop := IsSeparableExistsPred14 → IsMvpolyPolyCardExistsPred46

def IsMvpolyPolyPrimeExistsPred52 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (η : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, IsPolynomialRingsLePred194 X η a b →
    (((IsCombinatoricsGraphIffPred20 a b).filter fun x =>
        ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F).card : ℝ)
      ≤ δ * (IsCombinatoricsGraphIffPred20 a b).card

def IsPrimeCardExistsPred12 (f : ℤ[X]) (η : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
    (((Finset.Ioc ⌊X⌋ ⌊X + h⌋).filter fun m : ℤ =>
        ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ δ * h

def primeProdDef (k z : ℕ) : ℕ := ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, p ^ k

def IsCardAbsIffPred6 : Prop :=
  ∀ (n Q : ℕ), 0 < Q → ∀ P : (Fin n → ℤ) → Prop,
    (∀ x y : Fin n → ℤ, (∀ i, (Q : ℤ) ∣ x i - y i) → (P x ↔ P y)) →
      ∀ δ > (0 : ℝ), ∃ L : ℤ, ∀ a b : Fin n → ℤ, (∀ i, L ≤ b i - a i + 1) →
        |(((IsCombinatoricsGraphIffPred20 a b).filter P).card : ℝ)
            - (((mvpolyPolyDef_1214 n Q).filter P).card : ℝ) / (Q : ℝ) ^ n * (IsCombinatoricsGraphIffPred20 a b).card|
          ≤ δ * (IsCombinatoricsGraphIffPred20 a b).card

def IsMvpolyPolyPrimeLePred8 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ),
    (((mvpolyPolyDef_1214 n (primeProdDef k z)).filter fun x =>
        ∀ p : ℕ, p.Prime → p ≤ z → ¬ ((p : ℤ) ^ k ∣ MvPolynomial.eval x F)).card : ℝ)
      / (primeProdDef k z : ℝ) ^ n = mvpolyPolyPrimeDef_32 F k z

def IsMvpolyPolyTendstoEqPred2 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ),
    Tendsto (fun z => mvpolyPolyPrimeDef_32 F k z) atTop (𝓝 (mvpolyPolyMvpolyDef_252 F k))

def IsTendstoEqPred4 : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), Tendsto (fun z => primeProdDef_8 f k z) atTop (𝓝 (polynomialRingsDef_606 f k))

def IsMvpolyPolyCardExistsPred30 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ), 2 ≤ k → ∀ η > (0 : ℝ), IsMvpolyPolyPrimeExistsPred52 F η →
    ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, IsPolynomialRingsLePred194 X η a b →
      |(mvpolyPolyCardDef_20 F k a b : ℝ) - mvpolyPolyMvpolyDef_252 F k * (IsCombinatoricsGraphIffPred20 a b).card| ≤ δ * (IsCombinatoricsGraphIffPred20 a b).card

def IsPolynomialRingsEqPred860 : Prop :=
  IsCardAbsIffPred6 → IsMvpolyPolyPrimeLePred8 → IsMvpolyPolyTendstoEqPred2 → IsMvpolyPolyCardExistsPred30

def IsAbsExistsPred74 : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), 2 ≤ k → ∀ η > (0 : ℝ), IsPrimeCardExistsPred12 f η →
    ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
      |(cardDef_26 f k X h : ℝ) - polynomialRingsDef_606 f k * h| ≤ δ * h

def IsPolynomialRingsEqPred750 : Prop :=
  IsCardAbsIffPred6 → IsMvpolyPolyPrimeLePred8 → IsTendstoEqPred4 → IsAbsExistsPred74

def IsPolyDerivSeparableExistsPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    ∃ (u v : ℤ[X]) (D : ℤ), D ≠ 0 ∧ u * f + v * derivative f = Polynomial.C D

def IsPolyDerivPrimeLePred : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ) (p k : ℕ), p.Prime → 1 ≤ k → u * f + v * derivative f = Polynomial.C D →
    ¬ ((p : ℤ) ∣ D) → cardDef_90 f (p ^ k) ≤ f.natDegree

def IsPolyDerivPrimeExistsPred2 : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ), u * f + v * derivative f = Polynomial.C D → ∀ (A : ℤ) (H z : ℕ), 1 ≤ z →
    (((Finset.Ioc A (A + H)).filter fun m : ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℝ) ≤ (H : ℝ) / z ∧
        ¬ ((p : ℤ) ∣ D) ∧ (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ 2 * f.natDegree * H / z

def IsPolynomialRingsEqPred294 : Prop := IsPolyDerivPrimeLePred → IsPolyDerivPrimeExistsPred2

def IsCardLePred82 : Prop :=
  ∀ (S : Finset ℤ) (A : ℤ) (H l J j : ℕ), 0 < J → S ⊆ Finset.Ioc A (A + H) →
    (∀ m : ℤ, A - (J : ℤ) * l < m → m ≤ A + H →
      ((Finset.range J).filter fun i => m + (i : ℤ) * l ∈ S).card ≤ j) →
        (S.card : ℝ) * J ≤ j * ((H : ℝ) + J * l)

def IsPolySeparableProdExistsPred2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l : ℕ, 0 < l ∧ ∀ J : ℕ,
    ((∏ i ∈ Finset.range J, f.comp (Polynomial.X + Polynomial.C ((i : ℤ) * l))).map
      (Int.castRingHom ℚ)).Separable

def IsPrimeSeparableCardExistsPred8 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ η > (0 : ℝ), ∃ j₀ : ℕ, ∃ l : ℕ, 0 < l ∧
    ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ m : ℤ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
      ((Finset.range J).filter fun i => ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧
        (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ) * l)).card ≤ j₀

def IsPolynomialRingsEqPred1558 : Prop := IsPolySeparableProdExistsPred2 → IsCoprimeSeparableNatDegExistsPred → IsPrimeSeparableCardExistsPred8

def IsSeparableEqPred2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ η > (0 : ℝ), IsPrimeCardExistsPred12 f η

def IsPolynomialRingsEqPred1356 : Prop :=
  IsPolyDerivSeparableExistsPred → IsPolyDerivPrimeExistsPred2 → IsCardLePred82 → IsPrimeSeparableCardExistsPred8 → IsSeparableEqPred2

def IsPolynomialRingsEqPred1638 : Prop :=
  IsPolyDerivSeparableExistsPred → IsPolyDerivPrimeLePred → IsTendstoEqPred4 → IsPrimeSeparableIffPred2

def IsPolyEqPred2 : Prop := polynomialRingsDef_606 Polynomial.X 2 = 6 / π ^ 2

def IsPolynomialRingsIffPred20 : Prop := ∀ v : ℤ, IsPrimeDvdPred10 2 v ↔ Squarefree v

def IsPolynomialRingsEqPred760 : Prop :=
  IsSeparableAbsExistsPred → IsPrimeSeparableIffPred2 → IsPrimeSeparableAbsExistsPred2

def IsPolynomialRingsEqPred1300 : Prop :=
  IsSeparableAbsExistsPred → IsPolyEqPred2 → IsPolynomialRingsIffPred20 → IsCardAbsExistsPred

def IsPolynomialRingsEqPred1680 : Prop :=
  IsCardAbsExistsPred → IsPolynomialRingsExistsPred474

def IsMvpolyPolyPrimeExistsPred40 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), ∃ c : ℝ, ∀ p : ℕ, p.Prime → (∃ s, ¬ ((p : ℤ) ∣ R.coeff s)) →
    ∀ a b : Fin n → ℤ, (∀ i, (p : ℤ) ≤ b i - a i + 1) →
      (((IsCombinatoricsGraphIffPred20 a b).filter fun x => (p : ℤ) ∣ MvPolynomial.eval x R).card : ℝ)
        ≤ c * (IsCombinatoricsGraphIffPred20 a b).card / p

def IsMvpolyPolyCardExistsPred40 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 → ∃ c : ℝ, ∀ L : ℤ, 0 < L → ∀ a b : Fin n → ℤ,
    (∀ i, L ≤ b i - a i + 1) →
      (((IsCombinatoricsGraphIffPred20 a b).filter fun x => MvPolynomial.eval x R = 0).card : ℝ) ≤ c * (IsCombinatoricsGraphIffPred20 a b).card / L

def IsMvpolyPolyMvpolyDvdPred {n s : ℕ} (G : Fin s → MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ d : MvPolynomial (Fin n) ℚ, (∀ i, d ∣ MvPolynomial.map (Int.castRingHom ℚ) (G i)) → IsUnit d

def IsMvpolyPolyPrimeExistsPred32 (n : ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ), IsMvpolyPolyMvpolyDvdPred G → ∀ η > (0 : ℝ), ∃ c : ℝ,
    ∀ z : ℕ, 1 ≤ z → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, IsPolynomialRingsLePred194 X η a b →
      (((IsCombinatoricsGraphIffPred20 a b).filter fun x =>
          ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)).card : ℝ)
        ≤ c * (IsCombinatoricsGraphIffPred20 a b).card / z

def IsPolynomialRingsEqPred24 : Prop := ∀ n, IsMvpolyPolyPrimeExistsPred32 n

def IsPolynomialRingsEqPred8 : Prop := IsMvpolyPolyPrimeExistsPred32 0

def IsMvpolyPolySumExistsPred20 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), IsMvpolyPolyMvpolyDvdPred G →
    ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
      ∑ i, u i * G i = MvPolynomial.rename Fin.succ R

def IsMvpolyPolyCoeffDvdPred : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), IsMvpolyPolyMvpolyDvdPred G →
    ∀ d : MvPolynomial (Fin n) ℚ,
      (∀ i j, d ∣ MvPolynomial.map (Int.castRingHom ℚ) ((MvPolynomial.finSuccEquiv ℤ n (G i)).coeff j)) →
        IsUnit d

def IsPolynomialRingsEqPred644 : Prop := ∀ n, IsMvpolyPolyPrimeExistsPred32 n → IsMvpolyPolyPrimeExistsPred32 (n + 1)

def IsPolynomialRingsEqPred106 : Prop :=
  IsMvpolyPolyPrimeExistsPred40 → IsMvpolyPolyCardExistsPred40 → IsMvpolyPolySumExistsPred20 → IsMvpolyPolyCoeffDvdPred → IsPolynomialRingsEqPred644

def CoeffNatDegAbsStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : ℤ[X]) (α : K), f ≠ 0 → aeval α f = 0 →
    ht α ≤ log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|)

def IsDiscrCoeffNatDegExistsPred : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : ℤ[X]) (α : K), f ≠ 0 → f.natDegree ≤ r →
    aeval α f = 0 → IntermediateField.adjoin ℚ {α} = ⊤ →
      log |(discr K : ℝ)| ≤ c * (1 + log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|))

def PolyPrimeSpectrumDerivStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f u v φ : ℤ[X]) (D : ℤ) (α : K) (m : ℤ) (p : ℕ), p.Prime →
    u * f + v * derivative f = Polynomial.C D → ¬ ((p : ℤ) ∣ D) → φ ∣ f →
      Irreducible (φ.map (Int.castRingHom ℚ)) → aeval α φ = 0 → (p : ℤ) ∣ φ.eval m → (p : ℤ) ^ 2 ∣ f.eval m →
        ∃ w : HeightOneSpectrum (𝓞 K),
          w.valuation K (p : K) < 1 ∧ w.valuation K (α - m) ≤ w.valuation K (p : K) ^ 2

def PolyPrimeSpectrumValStruct2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K) (J : ℕ), (∀ i : ℕ, i < J → x ≠ (i : K)) →
    ∀ (I : Finset ℕ) (w : ℕ → HeightOneSpectrum (𝓞 K)) (y : ℕ → K), I ⊆ Finset.range J →
      (∀ i ∈ I, (w i).valuation K (y i) < 1 ∧ (w i).valuation K (x - i) ≤ (w i).valuation K (y i) ^ 2) →
        IsPrimeSpectrumIdealNormIdealLtPred4 (∏ i ∈ Finset.range J, (Polynomial.X - Polynomial.C (i : ℚ))) x
          ≤ ((J : ℝ) + 1) * ht x + J * log (2 * J)
            - (∑ i ∈ I, log (Ideal.absNorm (w i).asIdeal)) / finrank ℚ K

def IsPolyDerivPrimeExistsPred6 : Prop :=
  ∀ (r : ℕ) (a η : ℝ), 0 < η → ∃ j₀ : ℕ, ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (f u v : ℤ[X]) (D : ℤ), 1 ≤ f.natDegree → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ a) →
      u * f + v * derivative f = Polynomial.C D → D ≠ 0 → ∀ m : ℤ, |(m : ℝ)| ≤ 2 * X →
        (∀ i : ℕ, i < J → f.eval (m + i) ≠ 0) →
          ((Finset.range J).filter fun i => ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧ ¬ ((p : ℤ) ∣ D) ∧
            (p : ℤ) ^ 2 ∣ f.eval (m + i)).card ≤ j₀

def IsPolynomialRingsEqPred292 : Prop :=
  IsSeparableExistsPred14 → CoeffNatDegAbsStruct → IsDiscrCoeffNatDegExistsPred → PolyPrimeSpectrumDerivStruct → PolyPrimeSpectrumValStruct2 → IsPolyDerivPrimeExistsPred6

def IsPolyDerivPrimeExistsPred : Prop :=
  ∀ (r : ℕ) (a η : ℝ), 0 < η → ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (f u v : ℤ[X]) (D : ℤ), f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ a) →
      u * f + v * derivative f = Polynomial.C D → D ≠ 0 → ∀ A B : ℤ, -X ≤ (A : ℝ) → (B : ℝ) ≤ X →
        X ^ η ≤ ((B - A + 1 : ℤ) : ℝ) →
          (((Finset.Icc A B).filter fun m : ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ ((p : ℤ) ∣ D) ∧
            (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ δ * ((B - A + 1 : ℤ) : ℝ)

def IsPolynomialRingsEqPred296 : Prop := IsPolyDerivPrimeExistsPred2 → IsCardLePred82 → IsPolyDerivPrimeExistsPred6 → IsPolyDerivPrimeExistsPred

def IsMvpolyPolyDerivExistsPred26 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∃ (u v : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      u * MvPolynomial.finSuccEquiv ℤ n F + v * derivative (MvPolynomial.finSuccEquiv ℤ n F) = Polynomial.C D

def IsMvpolyPolyEqPred20 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    (MvPolynomial.finSuccEquiv ℤ n F).IsPrimitive → ∀ η > (0 : ℝ), IsMvpolyPolyPrimeExistsPred52 F η

def IsPolynomialRingsEqPred1264 : Prop := IsMvpolyPolyDerivExistsPred26 → IsPolyDerivPrimeExistsPred → IsPolynomialRingsEqPred24 → IsMvpolyPolyCardExistsPred40 → IsMvpolyPolyEqPred20

def IsMvpolyPolyEqPred58 : Prop :=
  ∀ n : ℕ, (∀ G : MvPolynomial (Fin n) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) →
      ∀ η > (0 : ℝ), IsMvpolyPolyPrimeExistsPred52 G η) →
    ∀ F : MvPolynomial (Fin (n + 1)) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
      ∀ η > (0 : ℝ), IsMvpolyPolyPrimeExistsPred52 F η

def IsPolynomialRingsEqPred170 : Prop := IsMvpolyPolyEqPred20 → IsPolynomialRingsEqPred24 → IsMvpolyPolyEqPred58

def IsMvpolyPolyEqPred46 : Prop :=
  ∀ F : MvPolynomial (Fin 0) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ η > (0 : ℝ), IsMvpolyPolyPrimeExistsPred52 F η

def IsMvpolyPolyEqPred108 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ η > (0 : ℝ), IsMvpolyPolyPrimeExistsPred52 F η

theorem abs_eq_lem_540 (h₀ : IsPolynomialRingsEqPred8) (hs : IsPolynomialRingsEqPred644) : IsPolynomialRingsEqPred24 := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => exact hs n ih

theorem abs_eq_lem_1158 (h₀ : IsMvpolyPolyEqPred46) (hs : IsMvpolyPolyEqPred58) : IsMvpolyPolyEqPred108 := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => exact hs n ih

theorem polynomial_rings_prop_lem_288 (hs : IsAbsExistsPred74) (ht : IsSeparableEqPred2) :
    IsSeparableAbsExistsPred :=
  fun f hf k hk η hη => hs f k hk η hη (ht f hf η hη)

theorem polynomial_rings_eq_lem_1508 (hs : IsMvpolyPolyCardExistsPred30) (ht : IsMvpolyPolyEqPred108) : IsMvpolyPolyCardExistsPred46 :=
  fun n F hF k hk η hη => hs n F k hk η hη (ht n F hF η hη)

theorem polynomial_rings_prop_lem_1480 (hS : IsAbsExistsPred74) (hB : IsPolyDerivSeparableExistsPred)
    (hM : IsPolyDerivPrimeExistsPred2) (hD : IsCardLePred82) (hP : IsPolySeparableProdExistsPred2) (hT : IsPolynomialRingsEqPred1356)
    (hL : IsPolynomialRingsEqPred1558) : IsPolynomialRingsEqPred838 :=
  fun hR => polynomial_rings_prop_lem_288 hS (hT hB hM hD (hL hP hR))

theorem polynomial_rings_prop_lem_386 (hS : IsMvpolyPolyCardExistsPred30) (hM : IsPolyDerivPrimeExistsPred2) (hD : IsCardLePred82)
    (hH : CoeffNatDegAbsStruct) (hC : IsDiscrCoeffNatDegExistsPred) (hQ : PolyPrimeSpectrumDerivStruct) (hU : PolyPrimeSpectrumValStruct2)
    (hL : IsPolynomialRingsEqPred292) (hF : IsPolynomialRingsEqPred296) (hB : IsMvpolyPolyDerivExistsPred26) (hE : IsPolynomialRingsEqPred24) (IsConvexMeasureExistsPred82 : IsMvpolyPolyCardExistsPred40)
    (hP : IsPolynomialRingsEqPred1264) (h₀ : IsMvpolyPolyEqPred46) (hI : IsPolynomialRingsEqPred170) : IsMvpolyPolyEqPred88 :=
  fun hR => polynomial_rings_eq_lem_1508 hS
    (abs_eq_lem_1158 h₀ (hI (hP hB (hF hM hD (hL hR hH hC hQ hU)) hE IsConvexMeasureExistsPred82) hE))

theorem polynomial_rings_prop_lem_100 (hK : IsPolynomialRingsEqPred838) (hI : IsPolynomialRingsEqPred760)
    (hP : IsPrimeSeparableIffPred2) : IsPolynomialRingsEqPred1426 :=
  fun hR => hI (hK hR) hP

theorem polynomial_rings_prop_lem_1204 (hK : IsPolynomialRingsEqPred838) (hF : IsPolynomialRingsEqPred1300)
    (hV : IsPolyEqPred2) (hT : IsPolynomialRingsIffPred20) : IsPolynomialRingsEqPred1162 :=
  fun hR => hF (hK hR) hV hT

theorem polynomial_rings_prop_lem_1430 (hS : IsPolynomialRingsEqPred1162)
    (hF : IsPolynomialRingsEqPred1680) : IsPolynomialRingsEqPred190 :=
  fun hR => hF (hS hR)

end Corollaries.PolynomialRingsNs910
