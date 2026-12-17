module
public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

private lemma aux_le_lem_636 {c F r : ℝ} (hc : 0 < c) (hF : 0 < F)
    (aux_sym_8976 : c * F ^ (1 - (1 / 4) : ℝ) ≤ r) (aux_sym_10764 : r ^ 2 ≤ F) : F ≤ c⁻¹ ^ 4 := by
  set x : ℝ := F ^ (1 / 4 : ℝ) with h_step_5469
  have hx : 0 < x := Real.rpow_pos_of_pos hF _
  have h_step_28230 : x ^ 4 = F := by
    rw [h_step_5469, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  have hx3 : F ^ (1 - (1 / 4) : ℝ) = x ^ 3 := by
    rw [h_step_5469, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  rw [hx3] at aux_sym_8976
  have hsq : (c * x ^ 3) ^ 2 ≤ x ^ 4 :=
    (pow_le_pow_left₀ (by positivity) aux_sym_8976 2).trans (h_step_28230 ▸ aux_sym_10764)
  have h_step_12763 : (c * x) ^ 2 * x ^ 4 ≤ 1 * x ^ 4 := by
    linarith [show (c * x ^ 3) ^ 2 = (c * x) ^ 2 * x ^ 4 by ring]
  have hcx : c * x ≤ 1 := by nlinarith [le_of_mul_le_mul_right h_step_12763 (pow_pos hx 4), mul_pos hc hx]
  have hxc : x ≤ c⁻¹ := by rw [← one_div, le_div_iff₀ hc]; linarith
  rw [← h_step_28230]
  exact pow_le_pow_left₀ hx.le hxc 4

theorem aux_lem_16638 : auxDef_13891 := by
  intro h_step_27684 h_step_3470
  obtain ⟨c, hc, hb⟩ := h_step_3470 (1 / 4) (by norm_num)
  refine (Set.finite_Iic (⌈c⁻¹ ^ 4⌉₊ + 1)).subset fun n hn => ?_
  have hpos : 0 < Nat.fib n := hn.1
  have hn1 : 1 ≤ n := Nat.fib_pos.mp hpos
  have aux_sym_10764 : aux_sym_9553 (Nat.fib n) ^ 2 ≤ Nat.fib n := h_step_27684 2 _ hn
  have hle := aux_le_lem_636 hc (by exact_mod_cast hpos) (hb n hn1)
    (by exact_mod_cast aux_sym_10764)
  have hceil : Nat.fib n ≤ ⌈c⁻¹ ^ 4⌉₊ := by exact_mod_cast hle.trans (Nat.le_ceil _)
  have := Nat.le_fib_add_one n
  simp only [Set.mem_Iic]
  omega

end AuxNs3019
