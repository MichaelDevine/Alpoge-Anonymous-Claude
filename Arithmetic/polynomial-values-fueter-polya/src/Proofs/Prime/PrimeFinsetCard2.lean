module
public import Proofs.Measure.MeasureIntegralComplex16
public import Proofs.Polynomial.PolyPrimeEval2
public import Proofs.General.Card26

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs3261

def primeFinsetCardDef_2 (K : ℕ → ℕ) : Prop := ∀ n s : ℕ, 1 ≤ s → ∀ (m : ℤ) (T : Finset (Fin 3 → ℤ)),
  (∀ y ∈ T, (∀ i, 3 * |y i| ≤ s) ∧ auxDef_7012 s (y 0) (y 1) (y 2) = m ∧
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ s ∧ ∀ i, (p : ℤ) ∣ y i)) →
      (T.card : ℝ) ≤ K n * (s : ℝ) ^ (1 / (n + 1) : ℝ)

def AuxNs5552 : Prop := ∀ K : ℕ → ℕ, primeFinsetCardDef_2 K →
  finsetCardSumDef_2 fun n => 8 * auxDef_2057 n * K (2 * n + 1)

end aux_sym_5167.AuxNs6785.AuxNs3261
