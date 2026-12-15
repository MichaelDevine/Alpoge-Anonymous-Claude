module
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrumStruct10

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs152

open NumberField IsDedekindDomain

private theorem core_arithmetic_iff_lem_308 {a : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) :
    (a ≤ 1 ↔ WithZero.log a ≤ 0) ∧ (a = 1 ↔ WithZero.log a = 0) ∧
      (a < 1 ↔ WithZero.log a < 0) := by
  have h := WithZero.exp_log ha
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_inj
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp

theorem val_ne_zero_lem_82 : PrimeSpectrumValStruct10 := by
  intro F _ _ v x hx
  have core_arithmetic_eq_lem_15176 : v.valuation F x ≠ 0 := by simpa using hx
  obtain ⟨h1, h2, h3⟩ := core_arithmetic_iff_lem_308 core_arithmetic_eq_lem_15176
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;> simp [valPrimeSpectrumDef_6]

end Arithmetic2.AbelianHeightsNs152
