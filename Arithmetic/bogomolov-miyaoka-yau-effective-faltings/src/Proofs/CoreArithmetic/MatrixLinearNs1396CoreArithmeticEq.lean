module
public import Proofs.ArtinGalois.MatrixLinearNs1396DiscrFinrankStruct

public section

namespace Arithmetic2.CurveReduction.MatrixLinearNs1396

open Finset

theorem core_arithmetic_eq_lem_7856 : IsSumExistsPred134 := by
  intro d
  refine ⟨d * 2 ^ ((d + 1) * d) + 1, fun D hD => ?_⟩
  set c := d * 2 ^ ((d + 1) * d) + 1 with hc
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hdc : d ≤ c := by
    have : d ≤ d * 2 ^ ((d + 1) * d) := Nat.le_mul_of_pos_right d (Nat.two_pow_pos _)
    omega
  have h_abs_hyp_36 : ∀ i ∈ range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤ 2 ^ ((d + 1) * d) * (D : ℝ) ^ c := by
    intro i hi
    have coreArithmeticDef_2274 : i < d := mem_range.mp hi
    rw [mul_pow, ← pow_mul]
    gcongr
    · exact one_le_two
    · omega
  calc 1 + ∑ i ∈ range d, ((2 : ℝ) ^ (d + 1) * D) ^ i
      ≤ (D : ℝ) ^ c + ∑ _i ∈ range d, 2 ^ ((d + 1) * d) * (D : ℝ) ^ c :=
        add_le_add (one_le_pow₀ hD1) (sum_le_sum h_abs_hyp_36)
    _ = c * (D : ℝ) ^ c := by
        rw [sum_const, card_range, nsmul_eq_mul, hc]
        push_cast
        ring

end Arithmetic2.CurveReduction.MatrixLinearNs1396
