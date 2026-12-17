module
public import Proofs.Polynomial.PolyPrimeCoprime4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

def primeCoprimeTendstoDef : Prop :=
  ∀ q a : ℕ, 1 ≤ q → a.Coprime q →
    Filter.Tendsto (fun X : ℕ => ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % q = a % q}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (1 / (q.totient : ℝ)))

def polyCardDef (f : ℤ[X]) (z : ℕ) : ℝ := ((aux_decl_59 f z).card : ℝ) / (auxDef_13184 z).totient

def aux_sym_7284 (f : ℤ[X]) (l : ℕ) : ℕ :=
  {a ∈ Finset.range (l ^ 2) | (a : ℕ).Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((a : ℕ) : ℤ)}.card

open scoped Classical in
def polyPrimeFinsetDef_14 (f : ℤ[X]) (X : ℕ) : ℕ :=
  {p ∈ Finset.range (X + 1) | p.Prime ∧ Squarefree (f.eval ((p : ℕ) : ℤ))}.card

def AuxNs512 : Prop :=
  ∀ (f : ℤ[X]) (z : ℕ),
    polyCardDef f z = ∏ l ∈ Finset.range (z + 1) with l.Prime, (aux_sym_7284 f l : ℝ) / (l ^ 2).totient

def AuxNs1562 : Prop :=
  primeCoprimeTendstoDef → ∀ (f : ℤ[X]) (z : ℕ),
    Filter.Tendsto (fun X : ℕ =>
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % auxDef_13184 z ∈ aux_decl_59 f z}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (polyCardDef f z))

def AuxNs1003 : Prop :=
  primeCoprimeTendstoDef → ∀ (f : ℤ[X]) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 0 < η →
    η ≤ 1 / 8 → (∃ C : ℝ, ∀ X : ℕ, (auxDef_3628 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      ∃ c : ℝ, Filter.Tendsto (polyCardDef f) Filter.atTop (nhds c) ∧
        Filter.Tendsto (fun X : ℕ => (polyPrimeFinsetDef_14 f X : ℝ) * Real.log X / X) Filter.atTop (nhds c)

end aux_sym_5167.AuxNs6011
