module

public import Proofs.General.ExpLog6

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs6602

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exp_log_le_lem_13 (a : ℝ) (ha : 0 ≤ a) (cH d aux_sym_10075 aux_sym_1105 c' aux_sym_2847 h_step_22687 : ℕ) (h_step_50520 : ℝ) (h_step_23129 : 1 ≤ h_step_50520) (h_step_14040 : 2 ≤ aux_sym_10075)
    (h_step_1921 : h_step_22687 ≤ aux_sym_10075) (hcR : aux_sym_2847 = h_step_22687 + 8) (h_step_44942 : aux_sym_2847 ≤ c') (h_step_6216 : 5 * aux_sym_10075 * h_step_50520 + 1 ≤ aux_sym_1105) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ (x T h lo Y Λ aux_sym_9065 Z : ℝ), x₀ ≤ x → x ^ c ≤ T →
      T ^ c ≤ h → (h * T) ^ c ≤ lo → (h * T) ^ c ≤ Λ → lo ≤ Y → Real.log Y ≤ B * Real.log x → x ≤ Z →
      Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) → 10 * h_step_50520 * max aux_sym_9065 1 ≤ Z →
      Z ^ (10 * (aux_sym_10075 + aux_sym_1105) + 100) ≤ h ∧ (Z ^ aux_sym_10075) ^ 20 ≤ T ∧ (Z ^ aux_sym_10075) ^ c' ≤ T ∧ (x ^ (a + 12)) ^ (cH + 1) ≤ T ∧
      (T ^ c)⁻¹ ≤ ((Z ^ aux_sym_10075) ^ (aux_sym_2847 + 2))⁻¹ ∧ (T ^ c)⁻¹ ≤ ((Z ^ aux_sym_10075) ^ aux_sym_2847)⁻¹ ∧ (T ^ c)⁻¹ ≤ (T ^ c')⁻¹ ∧
      (⌈Z⌉₊ : ℝ) * Real.log Y ≤ Z ^ aux_sym_10075 ∧ 1 ≤ h * x * Z ^ aux_sym_10075 ∧ (h * x * Z ^ aux_sym_10075) ^ c' ≤ lo ∧
      (h * x * Z ^ aux_sym_10075 * Z ^ aux_sym_10075) ^ c' ≤ Λ ∧ h * x * (Z ^ aux_sym_10075) ^ (c' + 1) ≤ Real.exp ((Z ^ aux_sym_10075) ^ 5) ∧
      (c' : ℝ) ≤ Z ^ aux_sym_10075 ∧ Z ^ 2 * Real.exp (((Z ^ aux_sym_10075) ^ 5) ^ h_step_50520 * h_step_50520) ≤ Real.exp (Z ^ aux_sym_1105) ∧
      h_step_50520 * max aux_sym_9065 1 * (Z ^ aux_sym_10075) ^ 2 * (10 * (((Z ^ aux_sym_10075) ^ aux_sym_2847)⁻¹ * (Z ^ aux_sym_10075) ^ 2)) ≤ ((Z ^ aux_sym_10075) ^ h_step_22687)⁻¹ ∧
      ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → β₁ ≤ h * x →
        (Z ^ aux_sym_10075) ^ c' ≤ β₁ ∧ (Z ^ aux_sym_10075) ^ aux_sym_2847 ≤ β₁ ∧ (β₁ * Z ^ aux_sym_10075) ^ aux_sym_2847 ≤ lo ∧ (β₁ * Z ^ aux_sym_10075) ^ aux_sym_2847 ≤ Λ ∧
          1 ≤ β₁ * Z ∧ β₁ * Z ≤ Real.exp ((Z ^ aux_sym_10075) ^ 5) := by
  subst hcR
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) ≤ K :=
    ⟨_, Nat.le_ceil _⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (a + 12) * ((cH + 1 : ℕ) : ℝ) ≤ A := ⟨_, Nat.le_ceil _⟩
  refine ⟨K * (10 * (aux_sym_10075 + aux_sym_1105) + 100 + aux_sym_10075 * (c' + 2) + 20 * aux_sym_10075 + 2) + A + c' + 1,
    fun c hc B => ?_⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = 2 * (|B| + 1 + (K : ℝ) * aux_sym_10075 * (c' + 1)) := ⟨_, rfl⟩
  refine ⟨max 10 (max (c' : ℝ) (4 * B' ^ 2)), ?_⟩
  intro x T h lo Y Λ aux_sym_9065 Z hx h_step_14262 h_step_19729 hlo hΛ h_step_40926 hY h_step_48475 h_step_25909 h_step_30074
  have h_step_40006 : 10 ≤ x := le_trans (le_max_left _ _) hx
  have h_step_56048 : (c' : ℝ) ≤ x := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hx
  have hxB : 4 * B' ^ 2 ≤ x := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_step_26009 : 10 ≤ Z := by linarith
  have aux_sym_1266 : 1 ≤ Z := by linarith
  have h_step_1054 : 0 < Z := by linarith
  have hZne : Z ≠ 0 := h_step_1054.ne'
  have h_step_15233 : aux_sym_10075 ≠ 0 := by omega
  have h_step_27326 : Z ≤ x ^ K := by
    calc Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := h_step_25909
      _ ≤ x ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hK
      _ = x ^ K := Real.rpow_natCast x K
  have h_step_33861 : c' ≤ c := by omega
  have aux_sym_9572 : 1 ≤ T := le_trans (one_le_pow₀ hx1) h_step_14262
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_54937 : ∀ m : ℕ, m ≤ c → x ^ m ≤ T := fun m hm =>
    le_trans (pow_le_pow_right₀ hx1 hm) h_step_14262
  have hZT : ∀ n : ℕ, n ≤ 10 * (aux_sym_10075 + aux_sym_1105) + 100 + aux_sym_10075 * (c' + 2) + 20 * aux_sym_10075 + 2 →
      Z ^ n ≤ T := by
    intro n hn
    calc Z ^ n ≤ (x ^ K) ^ n := pow_le_pow_left₀ h_step_1054.le h_step_27326 n
      _ = x ^ (K * n) := (pow_mul x K n).symm
      _ ≤ T := h_step_54937 _ (le_trans (Nat.mul_le_mul_left K hn) (by omega))
  have h_step_15323 : T ≤ T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_32167 : T ≤ h := le_trans h_step_15323 h_step_19729
  have h_step_23650 : 1 ≤ h := le_trans aux_sym_9572 h_step_32167
  have aux_sym_8602 : 0 < h := by linarith
  have h_step_17128 : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_33684 : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ lo := fun m hm =>
    le_trans (pow_le_pow_right₀ h_step_17128 hm) hlo
  have h_step_17882 : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ Λ := fun m hm =>
    le_trans (pow_le_pow_right₀ h_step_17128 hm) hΛ
  have h_step_37103 : h ≤ Y := by
    have h1 : h ≤ h * T := le_mul_of_one_le_right aux_sym_8602.le aux_sym_9572
    have h2 := h_step_33684 1 (by omega)
    rw [pow_one] at h2
    linarith
  have h_step_40752 : 1 ≤ Y := by linarith
  have h_step_33655 : 0 < Y := by linarith
  have h_step_51966 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_step_39010 : 0 ≤ Real.log Y := Real.log_nonneg h_step_40752
  have hKc : (0 : ℝ) ≤ (K : ℝ) * aux_sym_10075 * (c' + 1) := by positivity
  have h_step_1735 : 0 ≤ B' := by rw [hB']; positivity
  have h_step_2030 : B' * Real.log x ≤ x := by
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have h_step_52458 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    have h_step_11388 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have hsB : 2 * B' ≤ Real.sqrt x :=
      (Real.le_sqrt (by positivity) hx0.le).mpr (by linarith [show (2 * B') ^ 2 = 4 * B' ^ 2 by ring])
    have hl : Real.log x ≤ 2 * Real.sqrt x := by linarith
    calc B' * Real.log x ≤ B' * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hl h_step_1735
      _ = (2 * B') * Real.sqrt x := by ring
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hsB hs0
      _ = x := hss
  have h_step_55398 : Real.log Z ≤ K * Real.log x := by
    calc Real.log Z ≤ Real.log (x ^ K) := Real.log_le_log h_step_1054 h_step_27326
      _ = K * Real.log x := by rw [Real.log_pow]
  have h_step_8188 : Real.log Y ≤ |B| * Real.log x :=
    le_trans hY (mul_le_mul_of_nonneg_right (le_abs_self B) h_step_51966)
  have h_step_32202 : Real.log h ≤ Real.log Y := Real.log_le_log aux_sym_8602 h_step_37103
  have hZW : Z ≤ Z ^ aux_sym_10075 := le_self_pow₀ aux_sym_1266 h_step_15233
  have aux_sym_6200 : 1 ≤ Z ^ aux_sym_10075 := le_trans aux_sym_1266 hZW
  have h_step_30850 : 0 < Z ^ aux_sym_10075 := by linarith
  have hxW : x * Z ^ aux_sym_10075 ≤ T := by
    calc x * Z ^ aux_sym_10075 ≤ Z * Z ^ aux_sym_10075 := mul_le_mul_of_nonneg_right h_step_48475 h_step_30850.le
      _ = Z ^ (aux_sym_10075 + 1) := (pow_succ' Z aux_sym_10075).symm
      _ ≤ T := hZT _ (by omega)
  have h_step_23052 : x * Z ^ aux_sym_10075 * Z ^ aux_sym_10075 ≤ T := by
    calc x * Z ^ aux_sym_10075 * Z ^ aux_sym_10075 ≤ Z * Z ^ aux_sym_10075 * Z ^ aux_sym_10075 := by gcongr
      _ = Z ^ (2 * aux_sym_10075 + 1) := by rw [pow_succ', two_mul, pow_add];       ring
      _ ≤ T := hZT _ (by omega)
  have hP : h * x * (Z ^ aux_sym_10075) ^ (c' + 1) ≤ Real.exp ((Z ^ aux_sym_10075) ^ 5) := by
    have hP0 : 0 < h * x * (Z ^ aux_sym_10075) ^ (c' + 1) := by positivity
    rw [← Real.exp_log hP0, Real.exp_le_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h_step_41528 : Z ≤ (Z ^ aux_sym_10075) ^ 5 := by
      rw [← pow_mul]; exact le_self_pow₀ aux_sym_1266 (Nat.mul_ne_zero h_step_15233 (by norm_num))
    have h_step_12891 : ((c' + 1 : ℕ) : ℝ) * ((aux_sym_10075 : ℝ) * Real.log Z) ≤
        (K : ℝ) * aux_sym_10075 * (c' + 1) * Real.log x := by
      push_cast
      calc ((c' : ℝ) + 1) * ((aux_sym_10075 : ℝ) * Real.log Z) = (((c' : ℝ) + 1) * aux_sym_10075) * Real.log Z := by
            ring
        _ ≤ (((c' : ℝ) + 1) * aux_sym_10075) * (K * Real.log x) :=
            mul_le_mul_of_nonneg_left h_step_55398 (by positivity)
        _ = (K : ℝ) * aux_sym_10075 * (c' + 1) * Real.log x := by ring
    have hS : (|B| + 1 + (K : ℝ) * aux_sym_10075 * (c' + 1)) * Real.log x ≤ B' * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith [abs_nonneg B]) h_step_51966
    push_cast at h_step_12891 ⊢
    linarith [h_step_32202, h_step_8188, h_step_12891, hS, h_step_2030, h_step_48475, h_step_41528]
  have hceil : (⌈Z⌉₊ : ℝ) ≤ Z + 1 := (Nat.ceil_lt_add_one h_step_1054.le).le
  have h_step_25390 : Real.log Y ≤ Z / 2 := by
    have : |B| * Real.log x ≤ B' / 2 * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith) h_step_51966
    linarith [h_step_8188, h_step_2030, h_step_48475]
  have h_step_35835 : Z ^ 2 ≤ Z ^ aux_sym_10075 := pow_le_pow_right₀ aux_sym_1266 h_step_14040
  have hV : ((Z ^ aux_sym_10075) ^ 5) ^ h_step_50520 = Z ^ ((aux_sym_10075 : ℝ) * 5 * h_step_50520) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul h_step_1054.le]
    congr 1
    push_cast
    ring
  have h_step_23514 : (2 : ℝ) ≤ aux_sym_10075 := by exact_mod_cast h_step_14040
  have h_step_33505 : Z ^ 2 ≤ ((Z ^ aux_sym_10075) ^ 5) ^ h_step_50520 := by
    rw [hV, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le aux_sym_1266
    push_cast
    linarith [mul_le_mul h_step_23514 h_step_23129 zero_le_one (by positivity : (0 : ℝ) ≤ aux_sym_10075)]
  have h_step_27171 : Z * ((Z ^ aux_sym_10075) ^ 5) ^ h_step_50520 ≤ Z ^ aux_sym_1105 := by
    rw [hV, ← Real.rpow_natCast Z aux_sym_1105]
    calc Z * Z ^ ((aux_sym_10075 : ℝ) * 5 * h_step_50520) = Z ^ ((aux_sym_10075 : ℝ) * 5 * h_step_50520 + 1) := by
          rw [Real.rpow_add_one hZne]; ring
      _ ≤ Z ^ (aux_sym_1105 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_1266 (by linarith)
  have h_step_49575 : 10 * h_step_50520 ≤ Z := le_trans (le_mul_of_one_le_right (by positivity)
    (le_max_right _ _)) h_step_30074
  have hcM : 10 * h_step_50520 * max aux_sym_9065 1 ≤ (Z ^ aux_sym_10075) ^ 4 :=
    le_trans h_step_30074 (le_trans hZW (le_self_pow₀ aux_sym_6200 (by norm_num)))
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h_step_6239 : 0 < Real.exp 1 * Z := by positivity
  have h_step_1201 : ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → (Z ^ aux_sym_10075) ^ c' ≤ β₁ := by
    intro β₁ h_step_10953
    refine le_trans ?_ h_step_10953
    rw [le_div_iff₀ h_step_6239]
    calc (Z ^ aux_sym_10075) ^ c' * (Real.exp 1 * Z) ≤ (Z ^ aux_sym_10075) ^ c' * (Z * Z) := by
          gcongr; linarith
      _ = Z ^ (aux_sym_10075 * c' + 2) := by rw [← pow_mul, pow_add, sq]
      _ ≤ T := hZT _ (by have := Nat.mul_le_mul_left aux_sym_10075 (Nat.le_add_right c' 2); omega)
      _ ≤ h := h_step_32167
      _ ≤ h * x := le_mul_of_one_le_right aux_sym_8602.le hx1
  refine ⟨(hZT _ (by omega)).trans h_step_32167, by rw [← pow_mul]; exact hZT _ (by omega),
    by rw [← pow_mul]; exact hZT _ (by have := Nat.mul_le_mul_left aux_sym_10075 (Nat.le_add_right c' 2); omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP, ?_, ?_,
    ?_, fun β₁ h_step_10953 h_step_6493 => ?_⟩
  · calc (x ^ (a + 12)) ^ (cH + 1) = x ^ ((a + 12) * ((cH + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      _ ≤ x ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hA
      _ = x ^ A := Real.rpow_natCast x A
      _ ≤ T := h_step_54937 _ (by omega)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left aux_sym_10075 (show h_step_22687 + 8 + 2 ≤ c' + 2 by omega); omega)).trans h_step_15323)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left aux_sym_10075 (show h_step_22687 + 8 ≤ c' + 2 by omega); omega)).trans h_step_15323)
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 h_step_33861)
  · calc (⌈Z⌉₊ : ℝ) * Real.log Y ≤ (Z + 1) * (Z / 2) :=
          mul_le_mul hceil h_step_25390 h_step_39010 (by linarith)
      _ ≤ Z ^ 2 := by linarith [mul_nonneg h_step_1054.le (sub_nonneg.mpr aux_sym_1266)]
      _ ≤ Z ^ aux_sym_10075 := h_step_35835
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_23650 hx1) aux_sym_6200
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (h_step_33684 c' h_step_33861)
    calc h * x * Z ^ aux_sym_10075 = h * (x * Z ^ aux_sym_10075) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left hxW aux_sym_8602.le
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (h_step_17882 c' h_step_33861)
    calc h * x * Z ^ aux_sym_10075 * Z ^ aux_sym_10075 = h * (x * Z ^ aux_sym_10075 * Z ^ aux_sym_10075) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left h_step_23052 aux_sym_8602.le
  · linarith
  · calc Z ^ 2 * Real.exp (((Z ^ aux_sym_10075) ^ 5) ^ h_step_50520 * h_step_50520)
        ≤ Real.exp (Z ^ 2) * Real.exp (((Z ^ aux_sym_10075) ^ 5) ^ h_step_50520 * h_step_50520) := by
          gcongr; linarith [Real.add_one_le_exp (Z ^ 2)]
      _ = Real.exp (Z ^ 2 + ((Z ^ aux_sym_10075) ^ 5) ^ h_step_50520 * h_step_50520) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Z ^ aux_sym_1105) := by
          rw [Real.exp_le_exp]
          have hV0 : 0 ≤ ((Z ^ aux_sym_10075) ^ 5) ^ h_step_50520 := by positivity
          linarith [mul_nonneg (show 0 ≤ Z - h_step_50520 - 1 by linarith) hV0, h_step_27171, h_step_33505]
  · have hp0 : 0 < (Z ^ aux_sym_10075) ^ h_step_22687 := by positivity
    have h_step_18870 : 0 < (Z ^ aux_sym_10075) ^ 4 := by positivity
    calc h_step_50520 * max aux_sym_9065 1 * (Z ^ aux_sym_10075) ^ 2 * (10 * (((Z ^ aux_sym_10075) ^ (h_step_22687 + 8))⁻¹ * (Z ^ aux_sym_10075) ^ 2))
        = (10 * h_step_50520 * max aux_sym_9065 1) / (Z ^ aux_sym_10075) ^ 4 * ((Z ^ aux_sym_10075) ^ h_step_22687)⁻¹ := by
          rw [pow_add]; field_simp
      _ ≤ 1 * ((Z ^ aux_sym_10075) ^ h_step_22687)⁻¹ := by
          gcongr; exact (div_le_one h_step_18870).mpr  hcM
      _ = ((Z ^ aux_sym_10075) ^ h_step_22687)⁻¹ := one_mul _
  · have h_step_45916 : 0 < h * x / (Real.exp 1 * Z) := by positivity
    have h_step_49034 : 0 < β₁ := lt_of_lt_of_le h_step_45916 h_step_10953
    have h_step_1049 : β₁ * Z ^ aux_sym_10075 ≤ h * T := by
      calc β₁ * Z ^ aux_sym_10075 ≤ h * x * Z ^ aux_sym_10075 := by gcongr
        _ = h * (x * Z ^ aux_sym_10075) := by ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left           hxW     aux_sym_8602.le
    refine ⟨h_step_1201 β₁ h_step_10953, le_trans (pow_le_pow_right₀ aux_sym_6200 h_step_44942) (h_step_1201 β₁ h_step_10953),
      le_trans (pow_le_pow_left₀ (by positivity) h_step_1049 _) (h_step_33684 _ (by omega)),
      le_trans (pow_le_pow_left₀ (by positivity) h_step_1049 _) (h_step_17882 _ (by omega)), ?_, ?_⟩
    · have hxh : x ≤ h * x := le_mul_of_one_le_left    hx0.le h_step_23650
      have h1 : 1 ≤ h * x / Real.exp 1 := (one_le_div  he0).mpr (by linarith)
      calc (1 : ℝ) ≤ h * x / Real.exp 1 := h1
        _ = h * x / (Real.exp 1 * Z) * Z := by
            rw [div_mul_eq_mul_div, mul_div_mul_right  _ _ hZne]
        _ ≤ β₁ * Z := by gcongr
    · calc β₁ * Z ≤ h * x * Z := by gcongr
        _ ≤ h * x * (Z ^ aux_sym_10075) ^ (c' + 1) := by
            gcongr
            rw [← pow_mul]
            exact le_self_pow₀ aux_sym_1266 (Nat.mul_ne_zero h_step_15233 (by omega))
        _ ≤ _ := hP

end aux_sym_10207.AuxNs6602
