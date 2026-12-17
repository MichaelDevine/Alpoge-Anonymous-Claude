module

public import Proofs.Measure.MeasureIntegralComplex16

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs3261

namespace AuxNs3330

theorem aux_le_lem_2156 {ε : ℝ} (hε : 0 < ε) : (1 / ((⌈1 / ε⌉₊ : ℕ) + 1) : ℝ) ≤ ε := by
  have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < (⌈1 / ε⌉₊ : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ hε] at h1
  nlinarith

end AuxNs3330

open AuxNs3330 in
theorem aux_lem_6111 : AuxNs3330 := by
  intro K hK ε hε N hN s c
  have aux_sym_6804 : 0 < N := hN
  have h_step_40890 := hK ⌈1 / ε⌉₊ N aux_sym_6804 s c
    ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (N : ℤ) (2 * N)).filter
      fun x => ∑ i, x i = s ∧ ∑ i, x i ^ 3 = c) (by
    intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
    exact ⟨fun i => Finset.mem_Icc.mp (hx.1 i), hx.2⟩)
  refine h_step_40890.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (aux_le_lem_2156 hε)

end aux_sym_5167.AuxNs6785.AuxNs3261
