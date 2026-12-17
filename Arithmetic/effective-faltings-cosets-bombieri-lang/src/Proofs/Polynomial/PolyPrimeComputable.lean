module
public import Proofs.General.AuxLemmas1115
public import Proofs.General.AuxLemmas1155
public import Proofs.Finset.FinsetProd6
public import Proofs.Polynomial.PolyPrimeFinset8

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 Polynomial aux_sym_5167.AuxNs3164

def polyCoeffEvalDef (R : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (R f.natDegree H j : ℝ) * (aux_sym_9553 (f.eval m).natAbs : ℝ)

def AuxNs2611 : Prop := ∀ T : ℕ → ℕ → ℕ, auxDef_10262 T → polyCoeffEvalDef (auxDef_3431 T)

def AuxNs906 : Prop :=
  ∀ (k i : ℕ), |(∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1) : ℤ[X])).coeff i| ≤
    ((Nat.factorial (k + 1) : ℕ) : ℤ)

def AuxNs2940 : Prop :=
  AuxNs906 → ∀ R : ℕ → ℕ → ℕ → ℕ, polyCoeffEvalDef R →
    finsetProdDef_30 (fun k j => R k (Nat.factorial (k + 1)) j + 1)

def finsetProdDef_8 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (prodDef_55 m : ℝ)) ≤ (C k j : ℝ) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1))

def AuxNs4153 : Prop :=
  AuxNs5394 → AuxNs5331 → ∀ c : ℕ → ℕ → ℕ, finsetProdDef_30 c →
    finsetProdDef_8 (auxDef_10871 c)

def AuxNs1407 : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ m : ℤ, m ≠ 0 →
    |((f.eval m : ℤ) : ℝ)| ≤ ((f.natDegree + 1) * H : ℕ) * |(m : ℝ)| ^ f.natDegree

def polyPrimeFinsetDef_11 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℕ) (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      (finsetProdDef_24 S (f.eval m).natAbs : ℝ) ≤
        ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) * (C f.natDegree H j : ℝ) *
          |(m : ℝ)| ^ (1 + 1 / ((j : ℝ) + 1))

def AuxNs1461 : Prop :=
  AuxNs546 → AuxNs1407 → ∀ R : ℕ → ℕ → ℕ → ℕ, polyCoeffEvalDef R →
    polyPrimeFinsetDef_11 (auxDef_10924 R)

def AuxNs3615 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T →
    Computable (fun x : ℕ × ℕ × ℕ => auxDef_3431 T x.1 x.2.1 x.2.2) ∧
      Computable₂ (auxDef_12883 T) ∧ Computable₂ (auxDef_8269 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => auxDef_8716 T x.1 x.2.1 x.2.2)

end aux_sym_5167.AuxNs3164.AuxNs3439
