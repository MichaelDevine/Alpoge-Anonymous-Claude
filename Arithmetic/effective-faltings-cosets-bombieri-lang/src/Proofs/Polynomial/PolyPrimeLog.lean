module
public import Proofs.Polynomial.PolyPrimeLog4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

def auxDef_898 (r : ℕ) (A : ℝ) : ℝ := 1 / (8 * r * (|A| + 1))

def AuxNs5345 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l₀ : ℕ, ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) → ((prodDef_37 f S).map (Int.castRingHom ℚ)).Separable

def AuxNs4841 : Prop := ∀ (f : ℤ[X]) (S : Finset ℤ), (prodDef_37 f S).natDegree = S.card * f.natDegree

def polyFinsetEvalDef_4 : Prop :=
  ∀ (f : ℤ[X]) (S : Finset ℤ) (m : ℤ), (prodDef_37 f S).eval m = ∏ s ∈ S, f.eval (m + s)

def polyLogFinsetDef : Prop :=
  ∀ (f : ℤ[X]) (J : ℕ), ∃ C : ℝ, ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((prodDef_37 f S).coeff i : ℝ)|) ≤ C + J * f.natDegree * Real.log (1 + W)

def polyEvalDef_10 : Prop := ∀ (g : ℤ[X]) (a : ℤ), AuxNs3019.aux_decl_911 g a 1 = g.eval a

def AuxNs2848 : Prop :=
  ∀ (J : ℕ) (x : Fin J → ℤ) (p : Fin J → ℕ), (∀ i, (p i).Prime) → (∀ i, x i ≠ 0) → (∀ i, (p i : ℤ) ^ 2 ∣ x i) →
    aux_sym_4157.aux_sym_9553 (∏ i, x i).natAbs * ∏ i, p i ≤ (∏ i, x i).natAbs

def polyFinsetDef_7 : Prop :=
  ∀ (f : ℤ[X]) (A : ℝ) (l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    polyLogCoeffDef (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((prodDef_37 f S).map (Int.castRingHom ℚ)).Separable) →
    ∃ M : ℕ, ∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ auxDef_898 f.natDegree A →
      ¬ (polyPrimeEvalDef_15 f m ∧ polyPrimeEvalDef_15 f (m + s) ∧ polyPrimeEvalDef_15 f (m + t))

end aux_sym_5167.AuxNs6011
