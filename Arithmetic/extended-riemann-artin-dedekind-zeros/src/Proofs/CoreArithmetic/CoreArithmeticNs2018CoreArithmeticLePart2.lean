module
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs2018

theorem core_arithmetic_le_lem_70 {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
  linarith

theorem core_arithmetic_le_lem_1296 {c : ℕ} {T lo hi lam : ℝ} (hT : 100 ≤ T) (hlo : 0 < lo) (h_le_hyp_6216 : lo ≤ lam)
    (val_fld_4140 : lam ≤ 8 * T ^ 5 * hi) :
    (T ^ 24) ^ c ≤ ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ∧
      ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo / (4 * (T ^ 24) ^ c) ≤ lam / ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have hP1 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (one_le_pow₀ val_fld_5822)
  have hx1 : (1 : ℝ) ≤ lam / lo := (one_le_div hlo).mpr h_le_hyp_6216
  have polynomial_rings_lt_lem_106 : (1 : ℝ) ≤ ⌈lam / lo⌉₊ := hx1.trans (Nat.le_ceil _)
  have matrix_linear_eq_lem_2406 := core_arithmetic_le_lem_70 hx1
  have hm1 : (T ^ 24) ^ c ≤ (⌈(T ^ 24) ^ c⌉₊ : ℝ) := Nat.le_ceil _
  have matrix_linear_eq_zero_lem_508 := core_arithmetic_le_lem_70 hP1
  have h_le_hyp_11608 : 0 < lam := hlo.trans_le h_le_hyp_6216
  have hkle : (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ 4 * (lam / lo) * (T ^ 24) ^ c := by
    calc (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ (2 * (lam / lo)) * (2 * (T ^ 24) ^ c) :=
          mul_le_mul matrix_linear_eq_lem_2406 matrix_linear_eq_zero_lem_508 (Nat.cast_nonneg _) (by positivity)
      _ = 4 * (lam / lo) * (T ^ 24) ^ c := by ring
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ := by
    have : (0 : ℝ) < ⌈(T ^ 24) ^ c⌉₊ := by linarith
    exact mul_pos (by linarith) this
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · calc (T ^ 24) ^ c = 1 * (T ^ 24) ^ c := (one_mul _).symm
      _ ≤ (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ := mul_le_mul polynomial_rings_lt_lem_106 hm1 (by positivity) (by linarith)
  · have val_fld_5458 : 32 * T ^ 5 ≤ 40 * T ^ 24 := by
      have : T ^ 5 ≤ T ^ 24 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      have : 0 ≤ T ^ 5 := by positivity
      linarith
    have h_lt_hyp_202 : 0 ≤ hi / lo := by
      have : 0 ≤ hi := by
        by_contra hneg
        have hneg : hi < 0 := not_le.mp hneg
        have : 8 * T ^ 5 * hi < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
        linarith
      positivity
    calc (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ 4 * (lam / lo) * (T ^ 24) ^ c := hkle
      _ ≤ 4 * (8 * T ^ 5 * hi / lo) * (T ^ 24) ^ c := by gcongr
      _ = (hi / lo) * (T ^ 24) ^ c * (32 * T ^ 5) := by ring
      _ ≤ (hi / lo) * (T ^ 24) ^ c * (40 * T ^ 24) := by gcongr
      _ = 40 * (hi / lo) * (T ^ 24) ^ (c + 1) := by ring
  · rw [div_le_div_iff₀ (by positivity) core_arithmetic_exists_lem_758]
    calc lo * ((⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊) ≤ lo * (4 * (lam / lo) * (T ^ 24) ^ c) := by gcongr
      _ = lam * (4 * (T ^ 24) ^ c) := by field_simp

theorem core_arithmetic_le_lem_3230 {c : ℕ} {T lo hi : ℝ} (hT : 100 ≤ T) (hlo : 0 < lo) (hlh : lo < hi) :
    8 * hi / lo + 1 ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      (T ^ 24) ^ c ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo ≤ 2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ)) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) *
          (2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ))) ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have hR : (100 : ℝ) ≤ T ^ 24 := hT.trans (le_self_pow₀ val_fld_5822 (by norm_num))
  have hP1 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (by linarith)
  have hx1 : (1 : ℝ) ≤ hi / lo := (one_le_div hlo).mpr hlh.le
  have polynomial_rings_lt_lem_106 : hi / lo ≤ (⌈hi / lo⌉₊ : ℝ) := Nat.le_ceil _
  have matrix_linear_eq_lem_2406 := core_arithmetic_le_lem_70 hx1
  have hm1 : (T ^ 24) ^ c ≤ (⌈(T ^ 24) ^ c⌉₊ : ℝ) := Nat.le_ceil _
  have matrix_linear_eq_zero_lem_508 := core_arithmetic_le_lem_70 hP1
  set a : ℝ := (⌈hi / lo⌉₊ : ℝ) with ha
  set m : ℝ := (⌈(T ^ 24) ^ c⌉₊ : ℝ) with hm
  set P : ℝ := (T ^ 24) ^ c with hP
  set x : ℝ := hi / lo with hx
  have ham : x * 1 ≤ a * m := mul_le_mul polynomial_rings_lt_lem_106 (hP1.trans hm1) (by norm_num) (by linarith)
  have h_le_hyp_11492 : a * m ≤ (2 * x) * (2 * P) := mul_le_mul matrix_linear_eq_lem_2406 matrix_linear_eq_zero_lem_508 (by linarith) (by linarith)
  have core_arithmetic_eq_lem_1694 : (2 : ℝ) ≤ 8 * a * m + 1 := by nlinarith
  have h_lt_hyp_660 : (0 : ℝ) < 8 * a * m + 1 := by linarith
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : 8 * hi / lo = 8 * x := by rw [hx]; ring
    rw [this]; nlinarith
  · nlinarith
  · have hxP : 1 ≤ x * P := one_le_mul_of_one_le_of_one_le hx1 hP1
    calc 8 * a * m + 1 ≤ 8 * ((2 * x) * (2 * P)) + x * P := by nlinarith
      _ = x * P * 33 := by ring
      _ ≤ x * P * (40 * T ^ 24) := by gcongr; linarith
      _ = 40 * x * (T ^ 24) ^ (c + 1) := by rw [hP]; ring
  · have : 1 / (8 * a * m + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) core_arithmetic_eq_lem_1694
    nlinarith
  · have heq : (8 * a * m + 1) * (2 * lo * (1 - 1 / (8 * a * m + 1))) = 16 * lo * (a * m) := by
      field_simp; ring
    rw [heq]
    have h_step_hyp_15620 : lo * x = hi := by rw [hx]; field_simp
    calc 16 * lo * (a * m) ≤ 16 * lo * ((2 * x) * (2 * P)) := by gcongr
      _ = 64 * (lo * x) * P := by ring
      _ = 64 * hi * P := by rw [h_step_hyp_15620]
      _ ≤ 66 * hi * (P * T ^ 24) := by
          have hhi : 0 ≤ hi := by linarith
          have : P ≤ P * T ^ 24 := le_mul_of_one_le_right (by linarith) (by linarith)
          nlinarith
      _ = 66 * hi * (T ^ 24) ^ (c + 1) := by rw [hP]; ring

theorem core_arithmetic_le_lem_5196 {c C : ℕ} {S T lo hi lam : ℝ} {Y k : ℕ} (hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C)
    (hT : 100 ≤ T) (hTS : T ^ 24 ≤ S) (hlo : 1 ≤ lo) (hlh : lo < hi) (hX : (S * hi / lo) ^ C ≤ lo)
    (hY : (hi * S) ^ C ≤ Y) (val_fld_4140 : 0 < lam) (hk : (k : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1))
    (ht : lo / (4 * (T ^ 24) ^ c) ≤ lam / k) (h_le_hyp_3526 : lam ≤ 66 * hi * (T ^ 24) ^ (c + 1)) :
    ((k : ℝ) * T ^ 24) ^ c ≤ lam / k ∧ lam ^ c ≤ Y ∧ lam ≤ hi * (T ^ 24) ^ (c + 2) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have hR : (100 : ℝ) ≤ T ^ 24 := hT.trans (le_self_pow₀ val_fld_5822 (by norm_num))
  set R : ℝ := T ^ 24 with h_eq_hyp_7114
  have hS : (100 : ℝ) ≤ S := hR.trans hTS
  have h_le_hyp_15048 : (0 : ℝ) < lo := by linarith
  have hhi : (1 : ℝ) ≤ hi := by linarith
  have hx1 : (1 : ℝ) ≤ hi / lo := (one_le_div h_le_hyp_15048).mpr hlh.le
  have h_step_hyp_33446 : S * hi / lo = S * (hi / lo) := by ring
  have h_mem_hyp_1612 : S ≤ S * hi / lo := by rw [h_step_hyp_33446]; exact le_mul_of_one_le_right (by linarith) hx1
  set X : ℝ := S * hi / lo with h_step_hyp_53260
  have h_le_hyp_9488 : (100 : ℝ) ≤ X := hS.trans h_mem_hyp_1612
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have h_le_hyp_5738 : R ≤ X := hTS.trans h_mem_hyp_1612
  have val_fld_2826 : (c + 3) * c + (c + 1) ≤ C := by nlinarith
  have val_fld_1674 : (c + 2) * c ≤ C := by nlinarith
  have h_step_hyp_48278 : lam ≤ hi * R ^ (c + 2) := by
    calc lam ≤ 66 * hi * R ^ (c + 1) := h_le_hyp_3526
      _ ≤ R * hi * R ^ (c + 1) := by gcongr; linarith
      _ = hi * R ^ (c + 2) := by ring
  refine ⟨?_, ?_, h_step_hyp_48278⟩
  · have h_le_hyp_14672 : (k : ℝ) * R ≤ X ^ (c + 3) := by
      calc (k : ℝ) * R ≤ 40 * (hi / lo) * R ^ (c + 1) * R := by gcongr
        _ = 40 * ((hi / lo) * R) * R ^ (c + 1) := by ring
        _ ≤ X * X * X ^ (c + 1) := by
            have h1 : (hi / lo) * R ≤ X := by
              have := mul_le_mul_of_nonneg_left hTS (by positivity : (0 : ℝ) ≤ hi / lo)
              calc (hi / lo) * R ≤ (hi / lo) * S := this
                _ = X := by rw [h_step_hyp_33446]; ring
            have h2 : R ^ (c + 1) ≤ X ^ (c + 1) := pow_le_pow_left₀ (by linarith) h_le_hyp_5738 _
            gcongr; linarith
        _ = X ^ (c + 3) := by ring
    have h_le_hyp_3848 : 4 * R ^ c ≤ X ^ (c + 1) := by
      calc 4 * R ^ c ≤ X * X ^ c :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) h_le_hyp_5738 c) (by positivity) (by linarith)
        _ = X ^ (c + 1) := by ring
    have h_eq_hyp_322 : X ^ ((c + 3) * c) * (4 * R ^ c) ≤ lo := by
      calc X ^ ((c + 3) * c) * (4 * R ^ c) ≤ X ^ ((c + 3) * c) * X ^ (c + 1) := by gcongr
        _ = X ^ ((c + 3) * c + (c + 1)) := (pow_add X _ _).symm
        _ ≤ X ^ C := pow_le_pow_right₀ hX1 val_fld_2826
        _ ≤ lo := hX
    calc ((k : ℝ) * R) ^ c ≤ (X ^ (c + 3)) ^ c := pow_le_pow_left₀ (by positivity) h_le_hyp_14672 c
      _ = X ^ ((c + 3) * c) := by rw [← pow_mul]
      _ ≤ lo / (4 * R ^ c) := by rw [le_div_iff₀ (by positivity)]; exact h_eq_hyp_322
      _ ≤ lam / k := ht
  · have h_poly_hyp_94 : (1 : ℝ) ≤ hi * S := by nlinarith
    have hl : lam ≤ (hi * S) ^ (c + 2)     := by
      calc lam ≤ hi * R ^ (c + 2) := h_step_hyp_48278
        _ ≤ hi * S ^ (c + 2) := by gcongr
        _ ≤ hi ^ (c + 2) * S ^ (c + 2)     := by
            gcongr; exact le_self_pow₀     hhi (by omega)
        _ = (hi * S) ^ (c + 2) := by ring
    calc lam ^ c ≤ ((hi * S) ^ (c + 2))    ^ c := pow_le_pow_left₀ val_fld_4140.le hl c
      _ = (hi * S) ^ ((c + 2) * c) := by   rw [← pow_mul]
      _ ≤ (hi * S) ^ C := pow_le_pow_right₀ h_poly_hyp_94 val_fld_1674
      _ ≤ Y := hY

end AnalyticZeroFree.CoreArithmeticNs2018
