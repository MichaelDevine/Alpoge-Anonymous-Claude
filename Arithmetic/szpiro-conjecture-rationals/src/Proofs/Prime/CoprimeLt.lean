module

public import Proofs.Computability.CoprimeComputableFinset2

@[expose] public section

namespace AuxNs3019.AuxNs2509

private theorem coprime_lt_lem_4 {u v : ℤ} (hu : u ≠ 0) (aux_sym_6589 : 0 < v) (hw : u + v ≠ 0)
    (huv : IsCoprime u v) {p : ℕ × ℕ}
    (hp : p = if 0 < u then (u.natAbs, v.natAbs)
      else if 0 < u + v then ((u + v).natAbs, u.natAbs) else (v.natAbs, (u + v).natAbs)) :
    0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
      ((p.1 : ℤ) + p.2) = max (max |u| v) |u + v| ∧
      (p.1 : ℤ) * p.2 * (p.1 + p.2) = |u| * v * |u + v| := by
  obtain ⟨a, b, hab⟩ := huv
  split_ifs at hp with h₁ h₂ <;> subst hp
  · refine ⟨by omega, by omega, Int.isCoprime_iff_gcd_eq_one.mp ⟨a, b, hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_pos h₁, abs_of_pos aux_sym_6589,
        abs_of_pos (by omega : 0 < u + v)]
    omega
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b, a - b, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos h₂]
    · omega
    · ring
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b - a, a, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos aux_sym_6589,
        abs_of_neg (by omega : u + v < 0)]
    · omega
    · ring

theorem aux_lem_8448 : coprimeDef_23 := by
  intro A B hA hB hD
  have h4 : (4 * A ^ 3).natAbs = 4 * A.natAbs ^ 3 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have h_step_19903 : (27 * B ^ 2).natAbs = 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hg : 0 < auxDef_10842 A B := Nat.gcd_pos_of_pos_left _ (by positivity)
  have h_step_5611 : (0 : ℤ) < auxDef_10842 A B := by exact_mod_cast hg
  have h_step_8017 : (auxDef_10842 A B : ℤ) ∣ 4 * A ^ 3 := Int.natCast_dvd.mpr (h4 ▸ Nat.gcd_dvd_left _ _)
  have h_step_33835 : (auxDef_10842 A B : ℤ) ∣ 27 * B ^ 2 := Int.natCast_dvd.mpr (h_step_19903 ▸ Nat.gcd_dvd_right _ _)
  have hu : auxDef_9697 A B * auxDef_10842 A B = 4 * A ^ 3 := Int.ediv_mul_cancel h_step_8017
  have aux_sym_6589 : auxDef_11545 A B * auxDef_10842 A B = 27 * B ^ 2 := Int.ediv_mul_cancel h_step_33835
  have hw : (auxDef_9697 A B + auxDef_11545 A B) * auxDef_10842 A B = aux_sym_2112 A B := by
    rw [add_mul, hu, aux_sym_6589, aux_sym_2112]
  have hcop : IsCoprime (auxDef_9697 A B) (auxDef_11545 A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, auxDef_9697, auxDef_11545, Int.gcd_div h_step_8017 h_step_33835, Int.gcd, h4, h_step_19903,
      Int.natAbs_natCast]
    exact Nat.div_self hg
  have aux_sym_4104 : 0 < B ^ 2 := lt_of_le_of_ne (sq_nonneg B) (pow_ne_zero 2 hB).symm
  have h_step_33717 : 0 < auxDef_11545 A B := by nlinarith
  have hu0 : auxDef_9697 A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hu
    exact hA (by simpa using hu.symm)
  have hw0 : auxDef_9697 A B + auxDef_11545 A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hw
    exact hD hw.symm
  obtain ⟨ha, hb, hab, hsum, aux_sym_8200⟩ := coprime_lt_lem_4 (p := aux_sym_9843 A B) hu0 h_step_33717 hw0 hcop rfl
  have aux_sym_538 : |auxDef_9697 A B| * auxDef_10842 A B = 4 * |A| ^ 3 := by
    rw [← abs_of_pos h_step_5611, ← abs_mul, hu, abs_mul, abs_pow]
    norm_num
  have ev : auxDef_11545 A B * auxDef_10842 A B = 27 * |B| ^ 2 := by rw [aux_sym_6589, sq_abs]
  have aux_sym_8790 : |auxDef_9697 A B + auxDef_11545 A B| * auxDef_10842 A B = |aux_sym_2112 A B| := by
    rw [← abs_of_pos h_step_5611, ← abs_mul, hw]
  refine ⟨ha, hb, hab, ?_, ?_⟩ <;> rw [← Nat.cast_inj (R := ℤ)] <;> push_cast
  · rw [hsum, max_mul_of_nonneg _ _ h_step_5611.le, max_mul_of_nonneg _ _ h_step_5611.le, aux_sym_538, ev, aux_sym_8790]
  · calc _ = (|auxDef_9697 A B| * auxDef_10842 A B) * (auxDef_11545 A B * auxDef_10842 A B) *
          (|auxDef_9697 A B + auxDef_11545 A B| * auxDef_10842 A B) := by rw [aux_sym_8200]; ring
      _ = _ := by rw [aux_sym_538, ev, aux_sym_8790]

end AuxNs3019.AuxNs2509
