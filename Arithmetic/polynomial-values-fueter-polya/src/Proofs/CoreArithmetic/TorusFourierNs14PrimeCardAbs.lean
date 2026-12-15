module
public import Proofs.ConvexMeasure.TorusFourierNs14CardSumLe
public import Proofs.CoreArithmetic.TorusFourierNs14CoreArithmetic1470
public import Proofs.CoreArithmetic.TorusFourierNs28CoreArithmetic444

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.TorusFourierNs14

def IsPrimeCardAbsLePred (K : ℕ → ℕ) : Prop := ∀ n s : ℕ, 1 ≤ s → ∀ (m : ℤ) (T : Finset (Fin 3 → ℤ)),
  (∀ y ∈ T, (∀ i, 3 * |y i| ≤ s) ∧ coreArithmeticDef_1470 s (y 0) (y 1) (y 2) = m ∧
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ s ∧ ∀ i, (p : ℤ) ∣ y i)) →
      (T.card : ℝ) ≤ K n * (s : ℝ) ^ (1 / (n + 1) : ℝ)

def CombinatoricsGraphNs866 : Prop := ∀ K : ℕ → ℕ, IsPrimeCardAbsLePred K →
  IsCardSumLePred fun n => 8 * coreArithmeticDef_444 n * K (2 * n + 1)

end Arithmetic2.TorusFourierNs28.TorusFourierNs14
