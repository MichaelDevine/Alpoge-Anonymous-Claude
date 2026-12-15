import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart13

namespace Arithmetic2.AbelianHeights

open CoreArithmeticNs3868

private theorem abs_le_lem_970 (a b : ℕ) : Nat.lcm a b ≤ a * b := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> simp
  · exact Nat.le_of_dvd h (Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a))

private theorem core_arithmetic_le_lem_5386 (A b b' f n o j : ℕ) (hA : 512 ≤ A) (hb : b ≤ A)
    (hb' : b' ≤ A) (hf : f ≤ A) (hn : n ≤ A) (ho : o ≤ A) (hj : j ≤ A) :
    4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j ≤ A ^ 19 := by
  have hmb : max b 1 ≤ A := max_le hb (by omega)
  have h_le_hyp_12820 : max b' 1 ≤ A := max_le hb' (by omega)
  have h_step_hyp_53526 : Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))
      ≤ 4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))) :=
    (abs_le_lem_970 _ _).trans (Nat.mul_le_mul_left _ ((abs_le_lem_970 _ _).trans
      (Nat.mul_le_mul_left _ (abs_le_lem_970 _ _))))
  have hc : 100663296 ≤ A ^ 6 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hA 6)
  calc 4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1))
          (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j
      ≤ 4 * (2 * (4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j := by gcongr
    _ ≤ 4 * (2 * (4 * ((A * (2 * A) * (4 * A)) * (2 * A * (2 * 2))))) *
        (2 * A) * (2 * A * 4 * 12) * (4 * A * (2 * A * 4)) *
        (A * (2 * A) * (4 * A)) * A * A := by gcongr
    _ = 100663296 * A ^ 13 := by ring
    _ ≤ A ^ 6 * A ^ 13 := Nat.mul_le_mul_right _ hc
    _ = A ^ 19 := by ring

theorem core_arithmetic_le_lem_4186 : IsCoreArithmeticLePred104 := by
  intro h_eq_hyp_914 deriv_coeff_nat_deg_le_lem_6 hz h_norm_hyp_100 hframe r k m CoreArithmeticNs3500 h_step_hyp_24636 hr hm h_lt_hyp_576 h_step_hyp_10350 g
  have val_fld_5760 : ack 4 (g + 5) ≤ coreArithmeticDef_2796 r g := ack_mono_left (g + 5) hr
  have hA : 512 ≤ coreArithmeticDef_2796 r g :=
    le_trans (by norm_num)
      ((h_eq_hyp_914 0).trans ((ack_mono_right 4 (by omega : 0 + 5 ≤ g + 5)).trans val_fld_5760))
  calc coreArithmeticDef_1826 k m coreArithmeticDef_1654 coreArithmeticDef_318
          (fun g => matrixLinearDef_234 g (coreArithmeticDef_764 g)) (fun _ => 4) (fun _ => 12) CoreArithmeticNs3500 h_step_hyp_24636 g
      ≤ coreArithmeticDef_2796 r g ^ 19 :=
        core_arithmetic_le_lem_5386 _ _ _ _ _ _ _ hA ((hz g).trans val_fld_5760) ((h_norm_hyp_100 g).trans val_fld_5760)
          ((hframe g).trans val_fld_5760) (hm g) (h_lt_hyp_576 g) (h_step_hyp_10350 g)
    _ ≤ coreArithmeticDef_2796 r g ^ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ coreArithmeticDef_2796 (r + 15) g := deriv_coeff_nat_deg_le_lem_6 r (g + 5) (coreArithmeticDef_2796 r g) 5 le_rfl

end Arithmetic2.AbelianHeights

