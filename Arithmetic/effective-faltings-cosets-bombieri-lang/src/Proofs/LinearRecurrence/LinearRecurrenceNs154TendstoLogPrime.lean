module
public import Proofs.ZetaLSeries.LinearRecurrenceNs154PrimeExistsPred162

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

def IsTendstoLogPrimeLePred : Prop :=
  ∀ q a : ℕ, 1 ≤ q → a.Coprime q →
    Filter.Tendsto (fun X : ℕ => ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % q = a % q}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (1 / (q.totient : ℝ)))

def cardDef_32 (f : ℤ[X]) (z : ℕ) : ℝ := ((matrix_eq_of_norm_lem f z).card : ℝ) / (zetaLseriesDef_20 z).totient

def coprimeCardAbsDef (f : ℤ[X]) (l : ℕ) : ℕ :=
  {a ∈ Finset.range (l ^ 2) | (a : ℕ).Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((a : ℕ) : ℤ)}.card

open scoped Classical in
def primeCardAbsDef (f : ℤ[X]) (X : ℕ) : ℕ :=
  {p ∈ Finset.range (X + 1) | p.Prime ∧ Squarefree (f.eval ((p : ℕ) : ℤ))}.card

def CombinatoricsGraphNs46 : Prop :=
  ∀ (f : ℤ[X]) (z : ℕ),
    cardDef_32 f z = ∏ l ∈ Finset.range (z + 1) with l.Prime, (coprimeCardAbsDef f l : ℝ) / (l ^ 2).totient

def CombinatoricsGraphNs208 : Prop :=
  IsTendstoLogPrimeLePred → ∀ (f : ℤ[X]) (z : ℕ),
    Filter.Tendsto (fun X : ℕ =>
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % zetaLseriesDef_20 z ∈ matrix_eq_of_norm_lem f z}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (cardDef_32 f z))

def CombinatoricsGraphNs110 : Prop :=
  IsTendstoLogPrimeLePred → ∀ (f : ℤ[X]) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 0 < η →
    η ≤ 1 / 8 → (∃ C : ℝ, ∀ X : ℕ, (primeSpectrumIdealNormIdealDef_4 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      ∃ c : ℝ, Filter.Tendsto (cardDef_32 f) Filter.atTop (nhds c) ∧
        Filter.Tendsto (fun X : ℕ => (primeCardAbsDef f X : ℝ) * Real.log X / X) Filter.atTop (nhds c)

end Arithmetic2.LinearRecurrenceNs154
