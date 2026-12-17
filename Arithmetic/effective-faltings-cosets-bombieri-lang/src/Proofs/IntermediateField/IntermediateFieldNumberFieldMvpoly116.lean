module
public import Proofs.NumberField.NumberFieldPolyFinrank3

@[expose] public section

noncomputable section

open scoped Classical

namespace AuxNs3019.AuxNs2755

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157 Filter Topology

def primeDef_22 (k : ℕ) (v : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ k ∣ v)

def polyFinsetCardDef_14 (f : ℤ[X]) (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ)).card

def polyDef_61 (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (polyFinsetCardDef_14 f (p ^ k) : ℝ) / ((p : ℝ) ^ k)

def polyPrimeFinsetDef_10 (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, polyDef_61 f k p

def polyIInfDef (f : ℤ[X]) (k : ℕ) : ℝ := ⨅ z : ℕ, polyPrimeFinsetDef_10 f k z

def polyFinsetCardDef_4 (f : ℤ[X]) (k : ℕ) (X h : ℝ) : ℕ :=
  ((Finset.Ioc ⌊X⌋ ⌊X + h⌋).filter fun m : ℤ => primeDef_22 k (f.eval m)).card

def finsetDef_228 {n : ℕ} (a b : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (a i) (b i)

def auxDef_13122 {n : ℕ} (X η : ℝ) (a b : Fin n → ℤ) : Prop :=
  ∀ i, -X ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ X ∧ X ^ η ≤ ((b i - a i + 1 : ℤ) : ℝ)

def finsetDef_378 (n q : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) q

def aux_sym_6625 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℕ) : ℕ :=
  ((finsetDef_378 n q).filter fun x => (q : ℤ) ∣ MvPolynomial.eval x F).card

def auxDef_427 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) : ℝ :=
  1 - (aux_sym_6625 F (p ^ k) : ℝ) / ((p : ℝ) ^ k) ^ n

def mvpolyPrimeFinsetDef_4 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, auxDef_427 F k p

def mvpolyIInfDef_2 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : ℝ := ⨅ z : ℕ, mvpolyPrimeFinsetDef_4 F k z

def mvpolyCardEvalDef_4 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k : ℕ) (a b : Fin n → ℤ) : ℕ :=
  ((finsetDef_228 a b).filter fun x => primeDef_22 k (MvPolynomial.eval x F)).card

def polyDef_102 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k → ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ),
    ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
      |(polyFinsetCardDef_4 f k X h : ℝ) - polyIInfDef f k * h| ≤ δ * h

def auxDef_7388 : Prop := auxDef_917 → polyDef_102

def polyPrimeEvalDef_11 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < polyIInfDef f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ ((p : ℤ) ^ k ∣ f.eval m))

def polyPrimeEvalDef_3 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ ((p : ℤ) ^ k ∣ f.eval m)) → {m : ℤ | primeDef_22 k (f.eval m)}.Infinite

def auxDef_11989 : Prop := auxDef_917 → polyPrimeEvalDef_3

def auxDef_1942 : Prop :=
  ∀ η > (0 : ℝ), η ≤ 1 → ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    |(((Finset.Ioc ⌊X⌋ ⌊X + X ^ η⌋).filter fun m : ℤ => Squarefree m).card : ℝ) - 6 / π ^ 2 * X ^ η|
      ≤ δ * X ^ η

def auxDef_9840 : Prop := auxDef_917 → auxDef_1942

def auxDef_13004 : Prop :=
  ∀ η > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ m : ℤ, X < m ∧ (m : ℝ) ≤ X + X ^ η ∧ Squarefree m

def auxDef_2048 : Prop := auxDef_917 → auxDef_13004

def mvpolyCardDef_14 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ k : ℕ, 2 ≤ k → ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ,
      auxDef_13122 X η a b →
        |(mvpolyCardEvalDef_4 F k a b : ℝ) - mvpolyIInfDef_2 F k * (finsetDef_228 a b).card| ≤ δ * (finsetDef_228 a b).card

def auxDef_8727 : Prop := auxDef_11699 → mvpolyCardDef_14

def mvpolyPrimeCardDef_9 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (η : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, auxDef_13122 X η a b →
    (((finsetDef_228 a b).filter fun x =>
        ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F).card : ℝ)
      ≤ δ * (finsetDef_228 a b).card

def polyPrimeFinsetDef_12 (f : ℤ[X]) (η : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
    (((Finset.Ioc ⌊X⌋ ⌊X + h⌋).filter fun m : ℤ =>
        ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ δ * h

def primeFinsetProdDef_2 (k z : ℕ) : ℕ := ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, p ^ k

def auxDef_13074 : Prop :=
  ∀ (n Q : ℕ), 0 < Q → ∀ P : (Fin n → ℤ) → Prop,
    (∀ x y : Fin n → ℤ, (∀ i, (Q : ℤ) ∣ x i - y i) → (P x ↔ P y)) →
      ∀ δ > (0 : ℝ), ∃ L : ℤ, ∀ a b : Fin n → ℤ, (∀ i, L ≤ b i - a i + 1) →
        |(((finsetDef_228 a b).filter P).card : ℝ)
            - (((finsetDef_378 n Q).filter P).card : ℝ) / (Q : ℝ) ^ n * (finsetDef_228 a b).card|
          ≤ δ * (finsetDef_228 a b).card

def mvpolyPrimeCardDef_5 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ),
    (((finsetDef_378 n (primeFinsetProdDef_2 k z)).filter fun x =>
        ∀ p : ℕ, p.Prime → p ≤ z → ¬ ((p : ℤ) ^ k ∣ MvPolynomial.eval x F)).card : ℝ)
      / (primeFinsetProdDef_2 k z : ℝ) ^ n = mvpolyPrimeFinsetDef_4 F k z

def mvpolyTendstoNhdsDef_2 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ),
    Tendsto (fun z => mvpolyPrimeFinsetDef_4 F k z) atTop (𝓝 (mvpolyIInfDef_2 F k))

def polyTendstoNhdsDef : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), Tendsto (fun z => polyPrimeFinsetDef_10 f k z) atTop (𝓝 (polyIInfDef f k))

def mvpolyCardDef_8 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ), 2 ≤ k → ∀ η > (0 : ℝ), mvpolyPrimeCardDef_9 F η →
    ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, auxDef_13122 X η a b →
      |(mvpolyCardEvalDef_4 F k a b : ℝ) - mvpolyIInfDef_2 F k * (finsetDef_228 a b).card| ≤ δ * (finsetDef_228 a b).card

def auxDef_7547 : Prop :=
  auxDef_13074 → mvpolyPrimeCardDef_5 → mvpolyTendstoNhdsDef_2 → mvpolyCardDef_8

def polyDef_30 : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), 2 ≤ k → ∀ η > (0 : ℝ), polyPrimeFinsetDef_12 f η →
    ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
      |(polyFinsetCardDef_4 f k X h : ℝ) - polyIInfDef f k * h| ≤ δ * h

def auxDef_6794 : Prop :=
  auxDef_13074 → mvpolyPrimeCardDef_5 → polyTendstoNhdsDef → polyDef_30

def polyDef_126 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    ∃ (u v : ℤ[X]) (D : ℤ), D ≠ 0 ∧ u * f + v * derivative f = Polynomial.C D

def polyPrimeDef_3 : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ) (p k : ℕ), p.Prime → 1 ≤ k → u * f + v * derivative f = Polynomial.C D →
    ¬ ((p : ℤ) ∣ D) → polyFinsetCardDef_14 f (p ^ k) ≤ f.natDegree

def polyPrimeEvalDef_5 : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ), u * f + v * derivative f = Polynomial.C D → ∀ (A : ℤ) (H z : ℕ), 1 ≤ z →
    (((Finset.Ioc A (A + H)).filter fun m : ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℝ) ≤ (H : ℝ) / z ∧
        ¬ ((p : ℤ) ∣ D) ∧ (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ 2 * f.natDegree * H / z

def auxDef_3083 : Prop := polyPrimeDef_3 → polyPrimeEvalDef_5

def finsetCardDef_57 : Prop :=
  ∀ (S : Finset ℤ) (A : ℤ) (H l J j : ℕ), 0 < J → S ⊆ Finset.Ioc A (A + H) →
    (∀ m : ℤ, A - (J : ℤ) * l < m → m ≤ A + H →
      ((Finset.range J).filter fun i => m + (i : ℤ) * l ∈ S).card ≤ j) →
        (S.card : ℝ) * J ≤ j * ((H : ℝ) + J * l)

def polyFinsetProdDef_16 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l : ℕ, 0 < l ∧ ∀ J : ℕ,
    ((∏ i ∈ Finset.range J, f.comp (Polynomial.X + Polynomial.C ((i : ℤ) * l))).map
      (Int.castRingHom ℚ)).Separable

def polyPrimeFinsetDef_13 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ η > (0 : ℝ), ∃ j₀ : ℕ, ∃ l : ℕ, 0 < l ∧
    ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ m : ℤ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
      ((Finset.range J).filter fun i => ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧
        (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ) * l)).card ≤ j₀

def auxDef_13166 : Prop := polyFinsetProdDef_16 → auxDef_917 → polyPrimeFinsetDef_13

def polyDef_114 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ η > (0 : ℝ), polyPrimeFinsetDef_12 f η

def auxDef_11486 : Prop :=
  polyDef_126 → polyPrimeEvalDef_5 → finsetCardDef_57 → polyPrimeFinsetDef_13 → polyDef_114

def auxDef_13799 : Prop :=
  polyDef_126 → polyPrimeDef_3 → polyTendstoNhdsDef → polyPrimeEvalDef_11

def auxDef_3187 : Prop := polyIInfDef Polynomial.X 2 = 6 / π ^ 2

def auxDef_4357 : Prop := ∀ v : ℤ, primeDef_22 2 v ↔ Squarefree v

def auxDef_6857 : Prop :=
  polyDef_102 → polyPrimeEvalDef_11 → polyPrimeEvalDef_3

def auxDef_11089 : Prop :=
  polyDef_102 → auxDef_3187 → auxDef_4357 → auxDef_1942

def auxDef_14029 : Prop :=
  auxDef_1942 → auxDef_13004

def mvpolyPrimeCardDef_8 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), ∃ c : ℝ, ∀ p : ℕ, p.Prime → (∃ s, ¬ ((p : ℤ) ∣ R.coeff s)) →
    ∀ a b : Fin n → ℤ, (∀ i, (p : ℤ) ≤ b i - a i + 1) →
      (((finsetDef_228 a b).filter fun x => (p : ℤ) ∣ MvPolynomial.eval x R).card : ℝ)
        ≤ c * (finsetDef_228 a b).card / p

def mvpolyCardEvalDef_3 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 → ∃ c : ℝ, ∀ L : ℤ, 0 < L → ∀ a b : Fin n → ℤ,
    (∀ i, L ≤ b i - a i + 1) →
      (((finsetDef_228 a b).filter fun x => MvPolynomial.eval x R = 0).card : ℝ) ≤ c * (finsetDef_228 a b).card / L

def mvpolyDef_156 {n s : ℕ} (G : Fin s → MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ d : MvPolynomial (Fin n) ℚ, (∀ i, d ∣ MvPolynomial.map (Int.castRingHom ℚ) (G i)) → IsUnit d

def mvpolyPrimeCardDef_6 (n : ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ), mvpolyDef_156 G → ∀ η > (0 : ℝ), ∃ c : ℝ,
    ∀ z : ℕ, 1 ≤ z → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, auxDef_13122 X η a b →
      (((finsetDef_228 a b).filter fun x =>
          ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)).card : ℝ)
        ≤ c * (finsetDef_228 a b).card / z

def auxDef_429 : Prop := ∀ n, mvpolyPrimeCardDef_6 n

def auxDef_285 : Prop := mvpolyPrimeCardDef_6 0

def mvpolySumDef_34 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), mvpolyDef_156 G →
    ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
      ∑ i, u i * G i = MvPolynomial.rename Fin.succ R

def mvpolyCoeffDef_20 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), mvpolyDef_156 G →
    ∀ d : MvPolynomial (Fin n) ℚ,
      (∀ i j, d ∣ MvPolynomial.map (Int.castRingHom ℚ) ((MvPolynomial.finSuccEquiv ℤ n (G i)).coeff j)) →
        IsUnit d

def auxDef_5736 : Prop := ∀ n, mvpolyPrimeCardDef_6 n → mvpolyPrimeCardDef_6 (n + 1)

def auxDef_1406 : Prop :=
  mvpolyPrimeCardDef_8 → mvpolyCardEvalDef_3 → mvpolySumDef_34 → mvpolyCoeffDef_20 → auxDef_5736

def numberFieldPolyCoeffDef_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : ℤ[X]) (α : K), f ≠ 0 → aeval α f = 0 →
    ht α ≤ log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|)

def intermediateFieldNumberFieldPolyDef_2 : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : ℤ[X]) (α : K), f ≠ 0 → f.natDegree ≤ r →
    aeval α f = 0 → IntermediateField.adjoin ℚ {α} = ⊤ →
      log |(discr K : ℝ)| ≤ c * (1 + log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|))

def numberFieldPolyPrimeDef_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f u v φ : ℤ[X]) (D : ℤ) (α : K) (m : ℤ) (p : ℕ), p.Prime →
    u * f + v * derivative f = Polynomial.C D → ¬ ((p : ℤ) ∣ D) → φ ∣ f →
      Irreducible (φ.map (Int.castRingHom ℚ)) → aeval α φ = 0 → (p : ℤ) ∣ φ.eval m → (p : ℤ) ^ 2 ∣ f.eval m →
        ∃ w : HeightOneSpectrum (𝓞 K),
          w.valuation K (p : K) < 1 ∧ w.valuation K (α - m) ≤ w.valuation K (p : K) ^ 2

def numberFieldPolyFinrankDef_56 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K) (J : ℕ), (∀ i : ℕ, i < J → x ≠ (i : K)) →
    ∀ (I : Finset ℕ) (w : ℕ → HeightOneSpectrum (𝓞 K)) (y : ℕ → K), I ⊆ Finset.range J →
      (∀ i ∈ I, (w i).valuation K (y i) < 1 ∧ (w i).valuation K (x - i) ≤ (w i).valuation K (y i) ^ 2) →
        logSumDef_13 (∏ i ∈ Finset.range J, (Polynomial.X - Polynomial.C (i : ℚ))) x
          ≤ ((J : ℝ) + 1) * ht x + J * log (2 * J)
            - (∑ i ∈ I, log (Ideal.absNorm (w i).asIdeal)) / finrank ℚ K

def polyPrimeFinsetDef_5 : Prop :=
  ∀ (r : ℕ) (a η : ℝ), 0 < η → ∃ j₀ : ℕ, ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (f u v : ℤ[X]) (D : ℤ), 1 ≤ f.natDegree → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ a) →
      u * f + v * derivative f = Polynomial.C D → D ≠ 0 → ∀ m : ℤ, |(m : ℝ)| ≤ 2 * X →
        (∀ i : ℕ, i < J → f.eval (m + i) ≠ 0) →
          ((Finset.range J).filter fun i => ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧ ¬ ((p : ℤ) ∣ D) ∧
            (p : ℤ) ^ 2 ∣ f.eval (m + i)).card ≤ j₀

def auxDef_3068 : Prop :=
  auxDef_11699 → numberFieldPolyCoeffDef_3 → intermediateFieldNumberFieldPolyDef_2 → numberFieldPolyPrimeDef_2 → numberFieldPolyFinrankDef_56 → polyPrimeFinsetDef_5

def polyPrimeFinsetDef_2 : Prop :=
  ∀ (r : ℕ) (a η : ℝ), 0 < η → ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (f u v : ℤ[X]) (D : ℤ), f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ a) →
      u * f + v * derivative f = Polynomial.C D → D ≠ 0 → ∀ A B : ℤ, -X ≤ (A : ℝ) → (B : ℝ) ≤ X →
        X ^ η ≤ ((B - A + 1 : ℤ) : ℝ) →
          (((Finset.Icc A B).filter fun m : ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ ((p : ℤ) ∣ D) ∧
            (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ δ * ((B - A + 1 : ℤ) : ℝ)

def auxDef_3094 : Prop := polyPrimeEvalDef_5 → finsetCardDef_57 → polyPrimeFinsetDef_5 → polyPrimeFinsetDef_2

def mvpolyPolyDef_27 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∃ (u v : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      u * MvPolynomial.finSuccEquiv ℤ n F + v * derivative (MvPolynomial.finSuccEquiv ℤ n F) = Polynomial.C D

def mvpolyDef_33 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    (MvPolynomial.finSuccEquiv ℤ n F).IsPrimitive → ∀ η > (0 : ℝ), mvpolyPrimeCardDef_9 F η

def auxDef_10784 : Prop := mvpolyPolyDef_27 → polyPrimeFinsetDef_2 → auxDef_429 → mvpolyCardEvalDef_3 → mvpolyDef_33

def mvpolyDef_120 : Prop :=
  ∀ n : ℕ, (∀ G : MvPolynomial (Fin n) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) →
      ∀ η > (0 : ℝ), mvpolyPrimeCardDef_9 G η) →
    ∀ F : MvPolynomial (Fin (n + 1)) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
      ∀ η > (0 : ℝ), mvpolyPrimeCardDef_9 F η

def auxDef_1876 : Prop := mvpolyDef_33 → auxDef_429 → mvpolyDef_120

def mvpolyDef_93 : Prop :=
  ∀ F : MvPolynomial (Fin 0) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ η > (0 : ℝ), mvpolyPrimeCardDef_9 F η

def mvpolyDef_260 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ η > (0 : ℝ), mvpolyPrimeCardDef_9 F η

theorem aux_lem_11295 (h₀ : auxDef_285) (hs : auxDef_5736) : auxDef_429 := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => exact hs n ih

theorem aux_lem_24874 (h₀ : mvpolyDef_93) (hs : mvpolyDef_120) : mvpolyDef_260 := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => exact hs n ih

theorem aux_lem_4638 (hs : polyDef_30) (ht : polyDef_114) :
    polyDef_102 :=
  fun f hf k hk η hη => hs f k hk η hη (ht f hf η hη)

theorem aux_lem_7108 (hs : mvpolyCardDef_8) (ht : mvpolyDef_260) : mvpolyCardDef_14 :=
  fun n F hF k hk η hη => hs n F k hk η hη (ht n F hF η hη)

theorem aux_lem_24224 (hS : polyDef_30) (hB : polyDef_126)
    (hM : polyPrimeEvalDef_5) (hD : finsetCardDef_57) (hP : polyFinsetProdDef_16) (hT : auxDef_11486)
    (hL : auxDef_13166) : auxDef_7388 :=
  fun hR => aux_lem_4638 hS (hT hB hM hD (hL hP hR))

theorem aux_lem_6306 (hS : mvpolyCardDef_8) (hM : polyPrimeEvalDef_5) (hD : finsetCardDef_57)
    (hH : numberFieldPolyCoeffDef_3) (hC : intermediateFieldNumberFieldPolyDef_2) (hQ : numberFieldPolyPrimeDef_2) (hU : numberFieldPolyFinrankDef_56)
    (hL : auxDef_3068) (hF : auxDef_3094) (hB : mvpolyPolyDef_27) (hE : auxDef_429) (aux_sym_5944 : mvpolyCardEvalDef_3)
    (hP : auxDef_10784) (h₀ : mvpolyDef_93) (hI : auxDef_1876) : auxDef_8727 :=
  fun hR => aux_lem_7108 hS
    (aux_lem_24874 h₀ (hI (hP hB (hF hM hD (hL hR hH hC hQ hU)) hE aux_sym_5944) hE))

theorem aux_lem_1521 (hK : auxDef_7388) (hI : auxDef_6857)
    (hP : polyPrimeEvalDef_11) : auxDef_11989 :=
  fun hR => hI (hK hR) hP

theorem aux_lem_19637 (hK : auxDef_7388) (hF : auxDef_11089)
    (hV : auxDef_3187) (hT : auxDef_4357) : auxDef_9840 :=
  fun hR => hF (hK hR) hV hT

theorem aux_lem_23449 (hS : auxDef_9840)
    (hF : auxDef_14029) : auxDef_2048 :=
  fun hR => hF (hS hR)

end AuxNs3019.AuxNs2755
