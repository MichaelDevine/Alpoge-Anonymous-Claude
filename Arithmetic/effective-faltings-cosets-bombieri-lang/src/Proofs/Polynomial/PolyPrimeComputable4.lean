module
public import Proofs.Polynomial.PolyFinsetProd

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset Real AuxNs3019

def polyCoeffDef_46 (N₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ a b N L : ℕ, N₀ f.natDegree H k a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
      |(polyEvalDef_12 f k N L : ℝ) - polyPrimeIInfDef f k * L| ≤
        (L : ℝ) / ((b : ℝ) + 1)

def auxDef_5046 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, polyCoeffEvalDef_5 K →
    polyCoeffDef_46 (auxDef_7861 K)

def polyPrimeCoeffDef_2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      auxDef_1141 f.natDegree H k ≤ polyPrimeIInfDef f k

def polyPrimeCoeffDef (N₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H k ≤ N →
        ∃ m : ℤ, (N : ℤ) < m ∧ m ≤ 2 * N ∧ primeDef_10 k (f.eval m)

def auxDef_2001 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, polyCoeffEvalDef_5 K →
    polyPrimeCoeffDef (auxDef_2377 K)

open scoped Classical in
def auxDef_3947 (N₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b N L : ℕ, N₀ a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
    |(#{m ∈ Ioc N (N + L) | Squarefree m} : ℝ) - 6 / π ^ 2 * (L : ℝ)| ≤
      (L : ℝ) / ((b : ℝ) + 1)

def auxDef_1061 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, polyCoeffEvalDef_5 K →
    auxDef_3947 (auxDef_13088 K)

def auxDef_8666 (N₀ : ℕ → ℕ) : Prop :=
  ∀ a N L : ℕ, N₀ a ≤ N → N ≤ L ^ (a + 1) → L ≤ N → ∃ m ∈ Ioc N (N + L), Squarefree m

def auxDef_10335 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, polyCoeffEvalDef_5 K →
    auxDef_8666 (fun a => auxDef_13088 K a 1)

def computableDef_114 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
        auxDef_7861 K x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∧
      Computable (fun x : ℕ × ℕ × ℕ => auxDef_2377 K x.1 x.2.1 x.2.2) ∧
      Computable (fun x : ℕ × ℕ => auxDef_13088 K x.1 x.2)

def polyCoeffDef_53 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∃ (u v : ℤ[X]) (D : ℤ), D ≠ 0 ∧ |D| ≤ (auxDef_3375 f.natDegree H : ℤ) ∧
      u * f + v * derivative f = Polynomial.C D

def polyCoeffSumDef : Prop :=
  ∀ (f : ℤ[X]) (H J l : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (polyProdDef_5 f J l).natDegree = J * f.natDegree ∧
      ∑ i ∈ range (J * f.natDegree + 1), |((polyProdDef_5 f J l).coeff i : ℝ)| ≤
        auxDef_1113 f.natDegree H J l

def polyCoeffDef_17 : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (f.map (Int.castRingHom ℚ)).Separable →
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ((polyProdDef_5 f J (auxDef_5464 H)).map (Int.castRingHom ℚ)).Separable

open scoped Classical in
def polyPrimeCoeffDef_5 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, polyCoeffEvalDef_5 K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ (J : ℕ) (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * auxDef_5464 H : ℕ)) ≠ 0) →
        P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
            (p : ℤ) ^ 2 ∣ f.eval (m + (i * auxDef_5464 H : ℕ))} ≤
          auxDef_7391 K f.natDegree H J * (|(m : ℝ)| + 1) ^ 2

def auxDef_7268 : Prop :=
  polyCoeffSumDef → polyCoeffDef_17 → polyPrimeCoeffDef_5

def polyDef_151 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ z : ℕ, auxDef_3375 f.natDegree H + f.natDegree ≤ z →
      0 ≤ (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - polyPrimeIInfDef f k ∧
        (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - polyPrimeIInfDef f k ≤
          (f.natDegree : ℝ) / z

def auxDef_6708 : Prop := polyCoeffDef_53 → polyPrimeDef_3 → polyDef_151

open scoped Classical in
def polyPrimeEvalDef_8 : Prop :=
  ∀ (f : ℤ[X]) (k z N L : ℕ),
    |(#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
          ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) -
        L * ∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k)| ≤ 4 ^ (k * z)

open scoped Classical in
def polyPrimeCoeffDef_7 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, polyCoeffEvalDef_5 K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ a b N L : ℕ, auxDef_2961 K f.natDegree H a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
        (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ auxDef_6334 f.natDegree H b < p ∧
            (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1))

def auxDef_371 : Prop :=
  polyCoeffDef_53 → polyPrimeEvalDef_5 → finsetDef_18 → polyPrimeCoeffDef_5 →
    polyPrimeCoeffDef_7

def auxDef_2596 : Prop :=
  polyDef_151 → polyPrimeEvalDef_8 → polyPrimeCoeffDef_7 → auxDef_5046

def auxDef_5854 : Prop :=
  polyCoeffDef_53 → polyPrimeDef_3 → polyPrimeCoeffDef_2

def auxDef_5868 : Prop :=
  auxDef_5046 → polyPrimeCoeffDef_2 → auxDef_2001

def auxDef_5058 : Prop :=
  auxDef_5046 → auxDef_3187 → auxDef_1061

def auxDef_9416 : Prop :=
  auxDef_1061 → auxDef_10335

end AuxNs3019.AuxNs5030
