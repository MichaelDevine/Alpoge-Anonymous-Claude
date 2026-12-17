module
public import Proofs.Measure.MeasurableMeasureZmod67
public import Proofs.Prime.PrimeExpLogLe8
public import Proofs.Prime.PrimeLogFinsetEq2
public import Proofs.Measure.MeasurableMeasureIntegralEq44

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

namespace aux_sym_9833

open Real Filter

theorem prime_finset_eq_lem (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Iic n with p.Prime, f p = ∑ p ∈ Finset.Ioc 0 n with p.Prime, f p := by
  congr 1

theorem prime_log_le_lem_5 {x x' Z : ℝ} {m : ℕ} (hx : 1 ≤ x) (aux_sym_4595 : √x ≤ m) (hms : (m : ℝ) < √x + 1)
    (aux_sym_5944 : 1 ≤ Z) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (integralDef_11 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
          integralDef_11 (x' / p) / x') + 24 * (2 * log Z + 2) / √x := by
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have hxx : √x * √x = x := mul_self_sqrt (by linarith)
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 : x * (3 / √x) = 3 * √x := by
    rw [show x * (3 / √x) = 3 * (x / √x) by ring, div_sqrt]
  have hhi : (m : ℝ) ^ 2 ≤ x * (1 + 3 / √x) := by
    rw [mul_add, mul_one, h3]
    nlinarith [mul_lt_mul'' hms hms hm0 hm0]
  have aux_sym_4717 := prime_log_le_lem_17 (κ := integralDef_11)
    (fun y₀ y₁ h₀ h₁ => log_le_lem_311 h₀ h₁) hx0 hlo hhi aux_sym_5944
  rw [prime_finset_eq_lem, prime_finset_eq_lem, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) aux_sym_4717
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg p)
  rw [abs_sub_comm]
  exact le_trans (le_of_eq (by ring)) (le_abs_self _)

theorem aux_lem_17965 : auxDef_13446 := by
  unfold auxDef_13446 primeEventuallyFilterDef_4
  intro hW hH h_step_8071 hC hR δ hδ
  obtain ⟨c, c', aux_sym_9789, cH, hc, C, h_step_109⟩ := prime_exp_le_lem hW hH h_step_8071 hC hR
  obtain ⟨D, m₀, hP⟩ := log_le_lem_664 c c' aux_sym_9789 cH hc
  have hb : 0 < 1 / 2 - δ := by linarith
  have aux_sym_5417 := (isLittleO_log_rpow_rpow_atTop ((2 * c + 4 : ℕ) : ℝ) hb).bound one_pos
  refine ⟨(|C| + 96) * |D| ^ (2 * c + 4), ?_⟩
  filter_upwards [aux_sym_5417, eventually_ge_atTop (max 4 ((m₀ : ℝ) ^ 2))] with x hxl hx
  have h_step_28230 : 4 ≤ x := le_trans (le_max_left _ _) hx
  have h_step_41941 : (m₀ : ℝ) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := sqrt_nonneg x
  have aux_sym_4074 : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt h_step_28230
  have hxx : √x * √x = x := mul_self_sqrt hx0.le
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈√x⌉₊ := ⟨_, rfl⟩
  have aux_sym_4595 : √x ≤ m := hm ▸ Nat.le_ceil _
  have hms : (m : ℝ) < √x + 1 := hm ▸ Nat.ceil_lt_add_one hs0
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_54988 : (m : ℝ) ≤ x := by nlinarith
  have h_step_32365 : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h_step_9665 : m₀ ≤ m := by
    have h : (m₀ : ℝ) ≤ √x := by
      rw [← sqrt_sq (Nat.cast_nonneg m₀)]
      exact sqrt_le_sqrt h_step_41941
    exact_mod_cast h.trans aux_sym_4595
  obtain ⟨P, h_step_17589⟩ := hP m h_step_9665
  have h_step_55032 : 2 ≤ Real.exp (P.L * P.g.η) := P.exp_fld_10
  have h_step_31603 : 0 < Real.exp (P.L * P.g.η) := exp_pos _
  have aux_sym_1266 : 1 ≤ (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  refine ⟨Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2, ?_, (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2, le_rfl, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 h_step_55032) (sq_nonneg (m : ℝ))]
  have aux_sym_4717 := prime_log_le_lem_5 (x' := Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) (by linarith) aux_sym_4595 hms aux_sym_1266
  have hat := h_step_109 m P
  have h_step_7688 : (P.L : ℝ) * P.g.η ≤ log (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x) := by
    have h : Real.exp (P.L * P.g.η) ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x := by
      rw [le_div_iff₀ hx0]
      exact mul_le_mul_of_nonneg_left h_step_32365 h_step_31603.le
    calc (P.L : ℝ) * P.g.η = log (Real.exp (P.L * P.g.η)) := (log_exp _).symm
      _ ≤ _ := log_le_log h_step_31603 h
  have h_step_44469 : 2 ≤ P.ℓ := P.fld_2106
  have h_step_17668 : 0 ≤ P.ℓ ^ (2 * c + 4) := pow_nonneg (by linarith) _
  have h_step_15895 : P.ℓ ≤ P.ℓ ^ (2 * c + 4) := le_self_pow₀ (by linarith) (by omega)
  have hlm : 0 ≤ log (m : ℝ) := log_nonneg (by linarith)
  have h_step_37775 : P.ℓ ≤ |D| * log x :=
    h_step_17589.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) hlm).trans
      (mul_le_mul_of_nonneg_left (log_le_log hm0 h_step_54988) (abs_nonneg D)))
  have hL : log x ^ (2 * c + 4) ≤ x ^ (1 / 2 - δ) := by
    have h_step_13788 : 0 ≤ log x := log_nonneg (by linarith)
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg h_step_13788 _), abs_of_nonneg (rpow_nonneg hx0.le _)] at hxl
    exact hxl
  have aux_sym_5406 : P.ℓ ^ (2 * c + 4) ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := by
    calc P.ℓ ^ (2 * c + 4) ≤ (|D| * log x) ^ (2 * c + 4) := pow_le_pow_left₀ (by linarith) h_step_37775 _
      _ = |D| ^ (2 * c + 4) * log x ^ (2 * c + 4) := mul_pow _ _ _
      _ ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := mul_le_mul_of_nonneg_left hL (by positivity)
  have hZT : log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ :=
    (log_le_log (by linarith) P.aux_sym_3820).trans P.aux_sym_4668
  have h_step_52723 : 0 < √x := by linarith
  have aux_sym_4735 : C * P.ℓ ^ (2 * c + 4) / m ≤ |C| * P.ℓ ^ (2 * c + 4) / √x :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) h_step_17668) hm0.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) h_step_17668) h_step_52723 aux_sym_4595)
  have aux_sym_2947 : 24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      96 * P.ℓ ^ (2 * c + 4) / √x :=
    div_le_div_of_nonneg_right (by linarith) hs0
  have hE : C * P.ℓ ^ (2 * c + 4) / m +
      24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
    calc _ ≤ |C| * P.ℓ ^ (2 * c + 4) / √x + 96 * P.ℓ ^ (2 * c + 4) / √x := add_le_add aux_sym_4735 aux_sym_2947
      _ = (|C| + 96) * P.ℓ ^ (2 * c + 4) / √x := by ring
      _ ≤ (|C| + 96) * (|D| ^ (2 * c + 4) * x ^ (1 / 2 - δ)) / √x := by
        gcongr
      _ = (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
        rw [sqrt_eq_rpow, mul_div_assoc, mul_div_assoc, ← rpow_sub hx0,
          show (1 : ℝ) / 2 - δ - 1 / 2 = -δ by ring]
        ring
  linarith

end aux_sym_9833
