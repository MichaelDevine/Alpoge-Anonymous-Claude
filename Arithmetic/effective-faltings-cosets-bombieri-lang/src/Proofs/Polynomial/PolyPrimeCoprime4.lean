module
public import Proofs.Polynomial.PolyPrimeCoprime3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

def polyPrimeEvalDef_14 (f : ℤ[X]) : Prop := ∀ l : ℕ, l.Prime → ∃ a : ℤ, ¬ (l : ℤ) ∣ a ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval a

def auxDef_13184 (z : ℕ) : ℕ := primorial z ^ 2

def aux_decl_59 (f : ℤ[X]) (z : ℕ) : Finset ℕ :=
  {a ∈ Finset.range (auxDef_13184 z) |
    (a : ℕ).Coprime (auxDef_13184 z) ∧ ∀ l ∈ Finset.range (z + 1), l.Prime → ¬ (l : ℤ) ^ 2 ∣ f.eval ((a : ℕ) : ℤ)}

def primeLogFinsetDef_10 : Prop :=
  ∀ (q : ℕ) (a : ℤ) (X : ℕ), 1 ≤ q →
    ∑ p ∈ Finset.range (X + 1) with ((p : ℕ).Prime ∧ ((p : ℕ) : ℤ) ≡ a [ZMOD q]), Real.log p ≤ ((X : ℝ) / q + 1) * (2 * Real.log q + 3)

open scoped Classical in
def polyPrimeLogDef_2 : Prop :=
  ∀ (f : ℤ[X]) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 0 < η → η ≤ 1 / 8 →
    (∃ C : ℝ, ∀ X : ℕ, (auxDef_3628 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
    ∃ (z₀ : ℕ) (K : ℝ), ∀ z : ℕ, z₀ ≤ z → ∃ C : ℝ, ∀ X : ℕ,
      ∑ p ∈ Finset.range (X + 1) with
          ((p : ℕ).Prime ∧ f.eval ((p : ℕ) : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval ((p : ℕ) : ℤ)),
        Real.log p ≤ K * X * Real.log z / z + C * (X : ℝ) ^ (1 - η / 2)

def AuxNs767 : Prop :=
  ∀ (a : ℕ → ℝ) (α β θ : ℝ), (∀ n, 0 ≤ a n) → 0 ≤ α → 0 < θ → θ ≤ 1 →
    (∀ X : ℕ, ∑ n ∈ Finset.range (X + 1), a n ≤ α * X + β * (X : ℝ) ^ (1 - θ)) →
      ∃ C : ℝ, ∀ x : ℝ, 1 < x → x ≤ 2 →
        Summable (fun n : ℕ => a n / (n : ℝ) ^ x) ∧ ∑' n : ℕ, a n / (n : ℝ) ^ x ≤ 2 * α / (x - 1) + C

def AuxNs6613 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → polyPrimeEvalDef_14 f →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z : ℕ, c₀ * (auxDef_13184 z).totient ≤ (aux_decl_59 f z).card

def AuxNs1863 : Prop :=
  ∀ (q : ℕ) (S : Finset ℕ), 1 ≤ q → (∀ a ∈ S, a < q ∧ a.Coprime q) →
    ∃ C : ℝ, ∀ x : ℝ, 1 < x → x ≤ 2 →
      ((S.card : ℝ) / q.totient) / (x - 1) - C ≤
        ∑' n : ℕ, (if n % q ∈ S then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ x

def AuxNs956 : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 1 < x →
    Summable (fun n : ℕ => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) ^ x) ∧
      ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) ^ x ≤ C

def polyPrimeEvalDef_21 : Prop :=
  ∀ (f : ℤ[X]) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → polyPrimeEvalDef_14 f → 0 < η →
    η ≤ 1 / 8 → (∃ C : ℝ, ∀ X : ℕ, (auxDef_3628 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

end aux_sym_5167.AuxNs6011
