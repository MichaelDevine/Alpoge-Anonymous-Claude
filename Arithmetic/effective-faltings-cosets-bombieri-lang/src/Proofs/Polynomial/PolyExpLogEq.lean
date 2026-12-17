module
public import Proofs.Polynomial.PolyPrimeComputable
import Proofs.NumberField.NumberFieldPolyPrime2

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 Polynomial

namespace AuxNs2611

theorem eval_eq_of_poly_lem_29 (f : ℤ[X]) (m : ℤ) : aux_decl_911 f m 1 = f.eval m := by
  simp only [aux_decl_911, one_pow, mul_one, eval_eq_sum_range]

theorem log_le_lem_59 {c : ℤ} {H : ℕ} (hc : |c| ≤ (H : ℤ)) :
    Real.log (max 1 |(c : ℝ)|) ≤ (H : ℝ) := by
  have hcR : |(c : ℝ)| ≤ (H : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hc
  have hpos : (0 : ℝ) < max 1 |(c : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hle : max 1 |(c : ℝ)| ≤ (H : ℝ) + 1 :=
    max_le (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]) (by linarith)
  calc Real.log (max 1 |(c : ℝ)|) ≤ Real.log ((H : ℝ) + 1) := Real.log_le_log hpos hle
    _ ≤ (H : ℝ) + 1 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = H := by ring

theorem exp_le_lem_231 {x : ℝ} (hx : 0 ≤ x) : Real.exp x ≤ (3 : ℝ) ^ x := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h1 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  exact Real.exp_le_exp.mpr (by nlinarith)

end AuxNs2611

open AuxNs2611 in
theorem aux_lem_26942 : AuxNs2611 := by
  intro T hT f hsep hd H hH j m hm hf
  set d := f.natDegree
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hδ : 1 / ((j : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hA : (0 : ℝ) ≤ (T (d + 1) j : ℝ) := Nat.cast_nonneg _
  have hF := hT (d + 1) j (by omega)
  have aux_sym_398 : aux_decl_911 f m 1 = f.eval m := eval_eq_of_poly_lem_29 f m
  have key := aux_sym_5167.AuxNs6011.exp_le_of_poly_log_lem (n := d) hd hδ hA hF rfl hsep
    (B := (H : ℝ)) (fun i => log_le_lem_59 (hH i)) (a := m) (b := 1) isCoprime_one_right
    (by rw [aux_sym_398, one_mul]; exact hf)
  have hmax : max |(m : ℝ)| |((1 : ℤ) : ℝ)| = |(m : ℝ)| := by
    rw [Int.cast_one, abs_one, max_eq_left]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs hm
  rw [hmax, aux_sym_398, one_mul] at key
  set e : ℝ := (d : ℝ) - 1 - 1 / ((j : ℝ) + 1) with he
  set K : ℝ := (T (d + 1) j : ℝ) * (1 + (H : ℝ)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hed : e ≤ d := by
    have : 0 ≤ 1 / ((j : ℝ) + 1) := by positivity
    rw [he]; linarith
  have aux_sym_4200 : Real.exp (e * K) ≤ (auxDef_3431 T d H j : ℝ) := by
    have hc : (auxDef_3431 T d H j : ℝ) = (3 : ℝ) ^ ((d : ℝ) * K) := by
      rw [hK, auxDef_3431, Nat.cast_pow, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [hc]
    by_cases he0 : 0 ≤ e * K
    · calc Real.exp (e * K) ≤ (3 : ℝ) ^ (e * K) := exp_le_lem_231 he0
        _ ≤ (3 : ℝ) ^ ((d : ℝ) * K) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hed hK0)
    · calc Real.exp (e * K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        _ ≤ (3 : ℝ) ^ ((d : ℝ) * K) := Real.one_le_rpow (by norm_num) (by positivity)
  have h_step_3470 : (0 : ℝ) ≤ (aux_sym_9553 (f.eval m).natAbs : ℝ) := Nat.cast_nonneg _
  have aux_sym_4918 : |(m : ℝ)| ^ e ≤ Real.exp (e * K) * (aux_sym_9553 (f.eval m).natAbs : ℝ) := by
    have h2 : Real.exp (-(e * (T (d + 1) j : ℝ) * (1 + (H : ℝ)))) * Real.exp (e * K) = 1 := by
      rw [← Real.exp_add, hK]; ring_nf; exact Real.exp_zero
    calc |(m : ℝ)| ^ e
        = Real.exp (e * K) * (Real.exp (-(e * (T (d + 1) j : ℝ) * (1 + (H : ℝ)))) * |(m : ℝ)| ^ e) := by
          rw [← mul_assoc, mul_comm (Real.exp (e * K)), h2, one_mul]
      _ ≤ Real.exp (e * K) * (aux_sym_9553 (f.eval m).natAbs : ℝ) :=
          mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
  exact aux_sym_4918.trans (mul_le_mul_of_nonneg_right aux_sym_4200 h_step_3470)

end aux_sym_5167.AuxNs3164.AuxNs3439
