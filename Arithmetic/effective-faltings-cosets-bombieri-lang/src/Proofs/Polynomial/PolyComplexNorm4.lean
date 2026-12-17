module
public import Proofs.Polynomial.PolyCoeff3
public import Proofs.Polynomial.PolyPrimeLog

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial aux_sym_5167.AuxNs6011

def auxDef_7264 (r H A : ℕ) : ℕ := (3 * (r + 1) * (H + 1)) ^ (16 * r * (A + 1))

def auxDef_2543 (l₀ M : ℕ) : ℕ := 40 * (l₀ + 1) + 4 * M + 4

def auxDef_11682 (r H A : ℕ) : ℕ := auxDef_2543 (2 * H + 2) (auxDef_7264 r H A)

def AuxNs859 : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ (H : ℝ) + 1

def AuxNs678 : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (f.map (Int.castRingHom ℚ)).Separable → (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ((2 * H + 2 : ℕ) : ℤ) < |s - t|) → ((prodDef_37 f S).map (Int.castRingHom ℚ)).Separable

def AuxNs1773 : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((prodDef_37 f S).coeff i : ℝ)|) ≤
      J * Real.log (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) + J * f.natDegree * Real.log (1 + W)

def AuxNs2480 : Prop :=
  ∀ r H A : ℕ, 1 ≤ r →
    2 * ((A : ℝ) * (1 + 3 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 3 * r * Real.log 2)) <
        Real.log (auxDef_7264 r H A) ∧
      12 * Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) + 12 * r * Real.log 3 + 1 < Real.log (auxDef_7264 r H A)

def AuxNs3649 : Prop :=
  ∀ (f : ℤ[X]) (H A l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    polyLogCoeffDef (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((prodDef_37 f S).map (Int.castRingHom ℚ)).Separable) →
    ∀ m s t : ℕ, auxDef_7264 f.natDegree H A ≤ m → l₀ < s → s + l₀ < t →
      (t : ℝ) ≤ (m : ℝ) ^ auxDef_898 f.natDegree A → ¬ (polyPrimeEvalDef_15 f m ∧ polyPrimeEvalDef_15 f (m + s) ∧ polyPrimeEvalDef_15 f (m + t))

open scoped Classical in
def finsetCardDef_23 : Prop :=
  ∀ (P : ℕ → Prop) (η : ℝ) (l₀ M : ℕ), 0 < η → η ≤ 1 / 2 →
    (∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η → ¬ (P m ∧ P (m + s) ∧ P (m + t))) →
      ∀ X : ℕ, ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ (auxDef_2543 l₀ M : ℝ) * (X : ℝ) ^ (1 - η)

def AuxNs2253 : Prop := polyCoeffDef_50 auxDef_11682

end aux_sym_5167.AuxNs6011.AuxNs3439
