module
public import Proofs.Weierstrass.WeierstrassFinrankLog
public import Proofs.Polynomial.PolyPrimeLog2
public import Proofs.General.AuxLemmas1177

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real Polynomial

def polyCoeffDef_33 (E : ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 3 → ∀ H : ℝ, 2 ≤ H →
    (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b → b * aux_decl_911 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((3 : ℝ) - 1 - 1 / 16) ≤
        H ^ (E : ℝ) * (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ)

def auxDef_3362 (N : ℕ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B → ∀ P : auxDef_2138 A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, auxDef_12862 (n • P) → n.natAbs ≤ N

def logFinsetSumDef_3 (C : ℕ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B → ∀ P : auxDef_2138 A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), finsetDef_169 S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / logDef_64 A B)

def primeDef_110 (N : ℕ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → aux_sym_1463 A B → ∀ P : auxDef_2138 A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ auxDef_1567 (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ auxDef_1567 (m • P)

def auxDef_13089 (K c : ℕ) : ℕ := (c + auxDef_349) * auxDef_7795 K

def auxDef_8342 (K c : ℕ) : ℕ := (7 * c + auxDef_349) * auxDef_7795 K

def auxDef_10348 (K E : ℕ) : ℕ := 2 * (8 * auxDef_7795 K * (2 * E + 20) + 1) + 1

def auxDef_4702 : Prop :=
  ∀ K c : ℕ, auxDef_2696 (1 / 50) K → auxDef_2528 c →
    auxDef_3362 (auxDef_13089 K c)

def auxDef_10549 : Prop :=
  ∀ K c : ℕ, auxDef_2696 (1 / 50) K → numberFieldPolyFinrankDef_61 1 3 {2} c →
    logFinsetSumDef_3 (auxDef_8342 K c)

def auxDef_9518 : Prop :=
  ∀ K E : ℕ, auxDef_2696 (1 / 50) K → polyCoeffDef_33 E →
    primeDef_110 (auxDef_10348 K E)

def computableDef_61 : Prop :=
  Computable₂ auxDef_13089 ∧ Computable₂ auxDef_8342 ∧
    Computable₂ auxDef_10348

def logFinsetSumDef_26 (c : ℝ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + logDef_64 A B + ∑ p ∈ S, Real.log p)

def logDef_69 (ε C : ℝ) : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (aux_sym_9553 x.den) + C * logDef_64 A B

def auxDef_7338 : Prop :=
  ∀ c D : ℕ, auxDef_10552 → auxDef_6322 auxDef_349 → auxDef_8933 (1 / (D : ℝ)) →
    auxDef_2528 c → auxDef_3362 ((c + auxDef_349) * D)

def auxDef_10520 : Prop :=
  ∀ c : ℕ, numberFieldPolyFinrankDef_61 1 3 {2} c → logFinsetSumDef_26 (2 * c)

def auxDef_1503 : Prop :=
  ∀ c D : ℕ, auxDef_10552 → auxDef_6322 auxDef_349 →
    logFinsetSumDef_26 (2 * c) → auxDef_8933 (1 / (D : ℝ)) →
      logFinsetSumDef_3 ((7 * c + auxDef_349) * D)

def auxDef_668 : Prop :=
  ∀ E : ℕ, auxDef_4642 → polyCoeffDef_33 E → logDef_69 (1 / 16) (E + 2)

def auxDef_11516 : Prop :=
  ∀ D E : ℕ, auxDef_10552 → auxDef_6322 auxDef_349 →
    logDef_69 (1 / 16) (E + 2) → primeProdDef_5 → cardSumDef_2 →
      auxDef_8933 (1 / (D : ℝ)) →
        primeDef_110 (2 * (8 * D * (2 * E + 20) + 1) + 1)

end AuxNs3019
