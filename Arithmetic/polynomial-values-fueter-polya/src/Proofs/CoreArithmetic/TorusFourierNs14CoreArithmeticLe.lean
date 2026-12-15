module

public import Proofs.ConvexMeasure.TorusFourierNs14CardSumLe

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.TorusFourierNs14

namespace CoreArithmeticNs1958

theorem core_arithmetic_le_lem_1482 {ε : ℝ} (hε : 0 < ε) : (1 / ((⌈1 / ε⌉₊ : ℕ) + 1) : ℝ) ≤ ε := by
  have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < (⌈1 / ε⌉₊ : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ hε] at h1
  nlinarith

end CoreArithmeticNs1958

open CoreArithmeticNs1958 in
theorem core_arithmetic_lt_lem_142 : CoreArithmeticNs1958 := by
  intro K hK ε hε N hN s c
  have val_fld_4070 : 0 < N := hN
  have h_card_hyp_132 := hK ⌈1 / ε⌉₊ N val_fld_4070 s c
    ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (N : ℤ) (2 * N)).filter
      fun x => ∑ i, x i = s ∧ ∑ i, x i ^ 3 = c) (by
    intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
    exact ⟨fun i => Finset.mem_Icc.mp (hx.1 i), hx.2⟩)
  refine h_card_hyp_132.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (core_arithmetic_le_lem_1482 hε)

end Arithmetic2.TorusFourierNs28.TorusFourierNs14
