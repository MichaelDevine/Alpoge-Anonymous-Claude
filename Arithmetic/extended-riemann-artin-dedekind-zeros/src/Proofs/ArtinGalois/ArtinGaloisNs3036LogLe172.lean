module

public import Proofs.CoreArithmetic.ArtinGaloisNs3036CoreArithmetic1700

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs3036

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_le_lem_172 (a : ℝ) (ha : 0 ≤ a) (cH d convexMeasureDef_830 primitiveElementConstant c' matrixDef_284 h_le_hyp_6298 : ℕ) (h_step_hyp_57078 : ℝ) (h_le_hyp_6440 : 1 ≤ h_step_hyp_57078) (h_card_hyp_30 : 2 ≤ convexMeasureDef_830)
    (h_step_hyp_2238 : h_le_hyp_6298 ≤ convexMeasureDef_830) (hcR : matrixDef_284 = h_le_hyp_6298 + 8) (h_le_hyp_12520 : matrixDef_284 ≤ c') (h_eq_hyp_1070 : 5 * convexMeasureDef_830 * h_step_hyp_57078 + 1 ≤ primitiveElementConstant) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ (x T h lo Y Λ artinGaloisDef_1328 Z : ℝ), x₀ ≤ x → x ^ c ≤ T →
      T ^ c ≤ h → (h * T) ^ c ≤ lo → (h * T) ^ c ≤ Λ → lo ≤ Y → Real.log Y ≤ B * Real.log x → x ≤ Z →
      Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) → 10 * h_step_hyp_57078 * max artinGaloisDef_1328 1 ≤ Z →
      Z ^ (10 * (convexMeasureDef_830 + primitiveElementConstant) + 100) ≤ h ∧ (Z ^ convexMeasureDef_830) ^ 20 ≤ T ∧ (Z ^ convexMeasureDef_830) ^ c' ≤ T ∧ (x ^ (a + 12)) ^ (cH + 1) ≤ T ∧
      (T ^ c)⁻¹ ≤ ((Z ^ convexMeasureDef_830) ^ (matrixDef_284 + 2))⁻¹ ∧ (T ^ c)⁻¹ ≤ ((Z ^ convexMeasureDef_830) ^ matrixDef_284)⁻¹ ∧ (T ^ c)⁻¹ ≤ (T ^ c')⁻¹ ∧
      (⌈Z⌉₊ : ℝ) * Real.log Y ≤ Z ^ convexMeasureDef_830 ∧ 1 ≤ h * x * Z ^ convexMeasureDef_830 ∧ (h * x * Z ^ convexMeasureDef_830) ^ c' ≤ lo ∧
      (h * x * Z ^ convexMeasureDef_830 * Z ^ convexMeasureDef_830) ^ c' ≤ Λ ∧ h * x * (Z ^ convexMeasureDef_830) ^ (c' + 1) ≤ Real.exp ((Z ^ convexMeasureDef_830) ^ 5) ∧
      (c' : ℝ) ≤ Z ^ convexMeasureDef_830 ∧ Z ^ 2 * Real.exp (((Z ^ convexMeasureDef_830) ^ 5) ^ h_step_hyp_57078 * h_step_hyp_57078) ≤ Real.exp (Z ^ primitiveElementConstant) ∧
      h_step_hyp_57078 * max artinGaloisDef_1328 1 * (Z ^ convexMeasureDef_830) ^ 2 * (10 * (((Z ^ convexMeasureDef_830) ^ matrixDef_284)⁻¹ * (Z ^ convexMeasureDef_830) ^ 2)) ≤ ((Z ^ convexMeasureDef_830) ^ h_le_hyp_6298)⁻¹ ∧
      ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → β₁ ≤ h * x →
        (Z ^ convexMeasureDef_830) ^ c' ≤ β₁ ∧ (Z ^ convexMeasureDef_830) ^ matrixDef_284 ≤ β₁ ∧ (β₁ * Z ^ convexMeasureDef_830) ^ matrixDef_284 ≤ lo ∧ (β₁ * Z ^ convexMeasureDef_830) ^ matrixDef_284 ≤ Λ ∧
          1 ≤ β₁ * Z ∧ β₁ * Z ≤ Real.exp ((Z ^ convexMeasureDef_830) ^ 5) := by
  subst hcR
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) ≤ K :=
    ⟨_, Nat.le_ceil _⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (a + 12) * ((cH + 1 : ℕ) : ℝ) ≤ A := ⟨_, Nat.le_ceil _⟩
  refine ⟨K * (10 * (convexMeasureDef_830 + primitiveElementConstant) + 100 + convexMeasureDef_830 * (c' + 2) + 20 * convexMeasureDef_830 + 2) + A + c' + 1,
    fun c hc B => ?_⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = 2 * (|B| + 1 + (K : ℝ) * convexMeasureDef_830 * (c' + 1)) := ⟨_, rfl⟩
  refine ⟨max 10 (max (c' : ℝ) (4 * B' ^ 2)), ?_⟩
  intro x T h lo Y Λ artinGaloisDef_1328 Z hx h_step_hyp_16180 h_step_hyp_22314 hlo hΛ h_le_hyp_11400 hY h_step_hyp_54742 h_step_hyp_29334 h_mem_hyp_2318
  have h_ne_zero_hyp_1438 : 10 ≤ x := le_trans (le_max_left _ _) hx
  have h_cont_hyp_276 : (c' : ℝ) ≤ x := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hx
  have hxB : 4 * B' ^ 2 ≤ x := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_le_hyp_7250 : 10 ≤ Z := by linarith
  have val_fld_588 : 1 ≤ Z := by linarith
  have h_diff_hyp : 0 < Z := by linarith
  have hZne : Z ≠ 0 := h_diff_hyp.ne'
  have h_ne_zero_hyp_528 : convexMeasureDef_830 ≠ 0 := by omega
  have h_eq_hyp_4722 : Z ≤ x ^ K := by
    calc Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := h_step_hyp_29334
      _ ≤ x ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hK
      _ = x ^ K := Real.rpow_natCast x K
  have h_lt_hyp_1382 : c' ≤ c := by omega
  have val_fld_5822 : 1 ≤ T := le_trans (one_le_pow₀ hx1) h_step_hyp_16180
  have val_fld_2864 : 0 < T := by linarith
  have h_le_hyp_15124 : ∀ m : ℕ, m ≤ c → x ^ m ≤ T := fun m hm =>
    le_trans (pow_le_pow_right₀ hx1 hm) h_step_hyp_16180
  have hZT : ∀ n : ℕ, n ≤ 10 * (convexMeasureDef_830 + primitiveElementConstant) + 100 + convexMeasureDef_830 * (c' + 2) + 20 * convexMeasureDef_830 + 2 →
      Z ^ n ≤ T := by
    intro n hn
    calc Z ^ n ≤ (x ^ K) ^ n := pow_le_pow_left₀ h_diff_hyp.le h_eq_hyp_4722 n
      _ = x ^ (K * n) := (pow_mul x K n).symm
      _ ≤ T := h_le_hyp_15124 _ (le_trans (Nat.mul_le_mul_left K hn) (by omega))
  have h_le_hyp_4194 : T ≤ T ^ c := le_self_pow₀ val_fld_5822 (by omega)
  have h_step_hyp_36452 : T ≤ h := le_trans h_le_hyp_4194 h_step_hyp_22314
  have h_step_hyp_26740 : 1 ≤ h := le_trans val_fld_5822 h_step_hyp_36452
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have h_le_hyp_4734 : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_le_hyp_9464 : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ lo := fun m hm =>
    le_trans (pow_le_pow_right₀ h_le_hyp_4734 hm) hlo
  have h_step_hyp_20214 : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ Λ := fun m hm =>
    le_trans (pow_le_pow_right₀ h_le_hyp_4734 hm) hΛ
  have h_le_hyp_10410 : h ≤ Y := by
    have h1 : h ≤ h * T := le_mul_of_one_le_right infPlaceFinPlaceDiscrDef.le val_fld_5822
    have h2 := h_le_hyp_9464 1 (by omega)
    rw [pow_one] at h2
    linarith
  have h_le_hyp_11368 : 1 ≤ Y := by linarith
  have h_mem_hyp_2608 : 0 < Y := by linarith
  have h_log_hyp_534 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_log_le_hyp_808 : 0 ≤ Real.log Y := Real.log_nonneg h_le_hyp_11368
  have hKc : (0 : ℝ) ≤ (K : ℝ) * convexMeasureDef_830 * (c' + 1) := by positivity
  have h_le_hyp_490 : 0 ≤ B' := by rw [hB']; positivity
  have h_eq_hyp_322 : B' * Real.log x ≤ x := by
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have h_step_hyp_59286 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    have h_log_eq_hyp_6 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have hsB : 2 * B' ≤ Real.sqrt x :=
      (Real.le_sqrt (by positivity) hx0.le).mpr (by linarith [show (2 * B') ^ 2 = 4 * B' ^ 2 by ring])
    have hl : Real.log x ≤ 2 * Real.sqrt x := by linarith
    calc B' * Real.log x ≤ B' * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hl h_le_hyp_490
      _ = (2 * B') * Real.sqrt x := by ring
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hsB hs0
      _ = x := hss
  have h_log_card_le_hyp_24 : Real.log Z ≤ K * Real.log x := by
    calc Real.log Z ≤ Real.log (x ^ K) := Real.log_le_log h_diff_hyp h_eq_hyp_4722
      _ = K * Real.log x := by rw [Real.log_pow]
  have h_log_hyp_74 : Real.log Y ≤ |B| * Real.log x :=
    le_trans hY (mul_le_mul_of_nonneg_right (le_abs_self B) h_log_hyp_534)
  have h_step_hyp_36492 : Real.log h ≤ Real.log Y := Real.log_le_log infPlaceFinPlaceDiscrDef h_le_hyp_10410
  have hZW : Z ≤ Z ^ convexMeasureDef_830 := le_self_pow₀ val_fld_588 h_ne_zero_hyp_528
  have val_fld_3716 : 1 ≤ Z ^ convexMeasureDef_830 := le_trans val_fld_588 hZW
  have h_prod_ne_zero_hyp_6 : 0 < Z ^ convexMeasureDef_830 := by linarith
  have hxW : x * Z ^ convexMeasureDef_830 ≤ T := by
    calc x * Z ^ convexMeasureDef_830 ≤ Z * Z ^ convexMeasureDef_830 := mul_le_mul_of_nonneg_right h_step_hyp_54742 h_prod_ne_zero_hyp_6.le
      _ = Z ^ (convexMeasureDef_830 + 1) := (pow_succ' Z convexMeasureDef_830).symm
      _ ≤ T := hZT _ (by omega)
  have h_le_hyp_6410 : x * Z ^ convexMeasureDef_830 * Z ^ convexMeasureDef_830 ≤ T := by
    calc x * Z ^ convexMeasureDef_830 * Z ^ convexMeasureDef_830 ≤ Z * Z ^ convexMeasureDef_830 * Z ^ convexMeasureDef_830 := by gcongr
      _ = Z ^ (2 * convexMeasureDef_830 + 1) := by rw [pow_succ', two_mul, pow_add];       ring
      _ ≤ T := hZT _ (by omega)
  have hP : h * x * (Z ^ convexMeasureDef_830) ^ (c' + 1) ≤ Real.exp ((Z ^ convexMeasureDef_830) ^ 5) := by
    have hP0 : 0 < h * x * (Z ^ convexMeasureDef_830) ^ (c' + 1) := by positivity
    rw [← Real.exp_log hP0, Real.exp_le_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h_le_hyp_11548 : Z ≤ (Z ^ convexMeasureDef_830) ^ 5 := by
      rw [← pow_mul]; exact le_self_pow₀ val_fld_588 (Nat.mul_ne_zero h_ne_zero_hyp_528 (by norm_num))
    have h_eq_hyp_2230 : ((c' + 1 : ℕ) : ℝ) * ((convexMeasureDef_830 : ℝ) * Real.log Z) ≤
        (K : ℝ) * convexMeasureDef_830 * (c' + 1) * Real.log x := by
      push_cast
      calc ((c' : ℝ) + 1) * ((convexMeasureDef_830 : ℝ) * Real.log Z) = (((c' : ℝ) + 1) * convexMeasureDef_830) * Real.log Z := by
            ring
        _ ≤ (((c' : ℝ) + 1) * convexMeasureDef_830) * (K * Real.log x) :=
            mul_le_mul_of_nonneg_left h_log_card_le_hyp_24 (by positivity)
        _ = (K : ℝ) * convexMeasureDef_830 * (c' + 1) * Real.log x := by ring
    have hS : (|B| + 1 + (K : ℝ) * convexMeasureDef_830 * (c' + 1)) * Real.log x ≤ B' * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith [abs_nonneg B]) h_log_hyp_534
    push_cast at h_eq_hyp_2230 ⊢
    linarith [h_step_hyp_36492, h_log_hyp_74, h_eq_hyp_2230, hS, h_eq_hyp_322, h_step_hyp_54742, h_le_hyp_11548]
  have hceil : (⌈Z⌉₊ : ℝ) ≤ Z + 1 := (Nat.ceil_lt_add_one h_diff_hyp.le).le
  have h_log_le_hyp_500 : Real.log Y ≤ Z / 2 := by
    have : |B| * Real.log x ≤ B' / 2 * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith) h_log_hyp_534
    linarith [h_log_hyp_74, h_eq_hyp_322, h_step_hyp_54742]
  have h_le_hyp_10066 : Z ^ 2 ≤ Z ^ convexMeasureDef_830 := pow_le_pow_right₀ val_fld_588 h_card_hyp_30
  have hV : ((Z ^ convexMeasureDef_830) ^ 5) ^ h_step_hyp_57078 = Z ^ ((convexMeasureDef_830 : ℝ) * 5 * h_step_hyp_57078) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul h_diff_hyp.le]
    congr 1
    push_cast
    ring
  have h_le_hyp_6568 : (2 : ℝ) ≤ convexMeasureDef_830 := by exact_mod_cast h_card_hyp_30
  have h_le_hyp_9412 : Z ^ 2 ≤ ((Z ^ convexMeasureDef_830) ^ 5) ^ h_step_hyp_57078 := by
    rw [hV, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le val_fld_588
    push_cast
    linarith [mul_le_mul h_le_hyp_6568 h_le_hyp_6440 zero_le_one (by positivity : (0 : ℝ) ≤ convexMeasureDef_830)]
  have h_step_hyp_30780 : Z * ((Z ^ convexMeasureDef_830) ^ 5) ^ h_step_hyp_57078 ≤ Z ^ primitiveElementConstant := by
    rw [hV, ← Real.rpow_natCast Z primitiveElementConstant]
    calc Z * Z ^ ((convexMeasureDef_830 : ℝ) * 5 * h_step_hyp_57078) = Z ^ ((convexMeasureDef_830 : ℝ) * 5 * h_step_hyp_57078 + 1) := by
          rw [Real.rpow_add_one hZne]; ring
      _ ≤ Z ^ (primitiveElementConstant : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_588 (by linarith)
  have h_le_hyp_13696 : 10 * h_step_hyp_57078 ≤ Z := le_trans (le_mul_of_one_le_right (by positivity)
    (le_max_right _ _)) h_mem_hyp_2318
  have hcM : 10 * h_step_hyp_57078 * max artinGaloisDef_1328 1 ≤ (Z ^ convexMeasureDef_830) ^ 4 :=
    le_trans h_mem_hyp_2318 (le_trans hZW (le_self_pow₀ val_fld_3716 (by norm_num)))
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h_le_hyp_1658 : 0 < Real.exp 1 * Z := by positivity
  have h_step_hyp_1414 : ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → (Z ^ convexMeasureDef_830) ^ c' ≤ β₁ := by
    intro β₁ h_le_hyp_2972
    refine le_trans ?_ h_le_hyp_2972
    rw [le_div_iff₀ h_le_hyp_1658]
    calc (Z ^ convexMeasureDef_830) ^ c' * (Real.exp 1 * Z) ≤ (Z ^ convexMeasureDef_830) ^ c' * (Z * Z) := by
          gcongr; linarith
      _ = Z ^ (convexMeasureDef_830 * c' + 2) := by rw [← pow_mul, pow_add, sq]
      _ ≤ T := hZT _ (by have := Nat.mul_le_mul_left convexMeasureDef_830 (Nat.le_add_right c' 2); omega)
      _ ≤ h := h_step_hyp_36452
      _ ≤ h * x := le_mul_of_one_le_right infPlaceFinPlaceDiscrDef.le hx1
  refine ⟨(hZT _ (by omega)).trans h_step_hyp_36452, by rw [← pow_mul]; exact hZT _ (by omega),
    by rw [← pow_mul]; exact hZT _ (by have := Nat.mul_le_mul_left convexMeasureDef_830 (Nat.le_add_right c' 2); omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP, ?_, ?_,
    ?_, fun β₁ h_le_hyp_2972 h_le_hyp_1730 => ?_⟩
  · calc (x ^ (a + 12)) ^ (cH + 1) = x ^ ((a + 12) * ((cH + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      _ ≤ x ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hA
      _ = x ^ A := Real.rpow_natCast x A
      _ ≤ T := h_le_hyp_15124 _ (by omega)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left convexMeasureDef_830 (show h_le_hyp_6298 + 8 + 2 ≤ c' + 2 by omega); omega)).trans h_le_hyp_4194)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left convexMeasureDef_830 (show h_le_hyp_6298 + 8 ≤ c' + 2 by omega); omega)).trans h_le_hyp_4194)
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 h_lt_hyp_1382)
  · calc (⌈Z⌉₊ : ℝ) * Real.log Y ≤ (Z + 1) * (Z / 2) :=
          mul_le_mul hceil h_log_le_hyp_500 h_log_le_hyp_808 (by linarith)
      _ ≤ Z ^ 2 := by linarith [mul_nonneg h_diff_hyp.le (sub_nonneg.mpr val_fld_588)]
      _ ≤ Z ^ convexMeasureDef_830 := h_le_hyp_10066
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 hx1) val_fld_3716
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (h_le_hyp_9464 c' h_lt_hyp_1382)
    calc h * x * Z ^ convexMeasureDef_830 = h * (x * Z ^ convexMeasureDef_830) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left hxW infPlaceFinPlaceDiscrDef.le
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (h_step_hyp_20214 c' h_lt_hyp_1382)
    calc h * x * Z ^ convexMeasureDef_830 * Z ^ convexMeasureDef_830 = h * (x * Z ^ convexMeasureDef_830 * Z ^ convexMeasureDef_830) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left h_le_hyp_6410 infPlaceFinPlaceDiscrDef.le
  · linarith
  · calc Z ^ 2 * Real.exp (((Z ^ convexMeasureDef_830) ^ 5) ^ h_step_hyp_57078 * h_step_hyp_57078)
        ≤ Real.exp (Z ^ 2) * Real.exp (((Z ^ convexMeasureDef_830) ^ 5) ^ h_step_hyp_57078 * h_step_hyp_57078) := by
          gcongr; linarith [Real.add_one_le_exp (Z ^ 2)]
      _ = Real.exp (Z ^ 2 + ((Z ^ convexMeasureDef_830) ^ 5) ^ h_step_hyp_57078 * h_step_hyp_57078) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Z ^ primitiveElementConstant) := by
          rw [Real.exp_le_exp]
          have hV0 : 0 ≤ ((Z ^ convexMeasureDef_830) ^ 5) ^ h_step_hyp_57078 := by positivity
          linarith [mul_nonneg (show 0 ≤ Z - h_step_hyp_57078 - 1 by linarith) hV0, h_step_hyp_30780, h_le_hyp_9412]
  · have hp0 : 0 < (Z ^ convexMeasureDef_830) ^ h_le_hyp_6298 := by positivity
    have h_step_hyp_21354 : 0 < (Z ^ convexMeasureDef_830) ^ 4 := by positivity
    calc h_step_hyp_57078 * max artinGaloisDef_1328 1 * (Z ^ convexMeasureDef_830) ^ 2 * (10 * (((Z ^ convexMeasureDef_830) ^ (h_le_hyp_6298 + 8))⁻¹ * (Z ^ convexMeasureDef_830) ^ 2))
        = (10 * h_step_hyp_57078 * max artinGaloisDef_1328 1) / (Z ^ convexMeasureDef_830) ^ 4 * ((Z ^ convexMeasureDef_830) ^ h_le_hyp_6298)⁻¹ := by
          rw [pow_add]; field_simp
      _ ≤ 1 * ((Z ^ convexMeasureDef_830) ^ h_le_hyp_6298)⁻¹ := by
          gcongr; exact (div_le_one h_step_hyp_21354).mpr  hcM
      _ = ((Z ^ convexMeasureDef_830) ^ h_le_hyp_6298)⁻¹ := one_mul _
  · have h_ne_zero_hyp_1696 : 0 < h * x / (Real.exp 1 * Z) := by positivity
    have h_lt_hyp_2036 : 0 < β₁ := lt_of_lt_of_le h_ne_zero_hyp_1696 h_le_hyp_2972
    have h_step_hyp_1226 : β₁ * Z ^ convexMeasureDef_830 ≤ h * T := by
      calc β₁ * Z ^ convexMeasureDef_830 ≤ h * x * Z ^ convexMeasureDef_830 := by gcongr
        _ = h * (x * Z ^ convexMeasureDef_830) := by ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left           hxW     infPlaceFinPlaceDiscrDef.le
    refine ⟨h_step_hyp_1414 β₁ h_le_hyp_2972, le_trans (pow_le_pow_right₀ val_fld_3716 h_le_hyp_12520) (h_step_hyp_1414 β₁ h_le_hyp_2972),
      le_trans (pow_le_pow_left₀ (by positivity) h_step_hyp_1226 _) (h_le_hyp_9464 _ (by omega)),
      le_trans (pow_le_pow_left₀ (by positivity) h_step_hyp_1226 _) (h_step_hyp_20214 _ (by omega)), ?_, ?_⟩
    · have hxh : x ≤ h * x := le_mul_of_one_le_left    hx0.le h_step_hyp_26740
      have h1 : 1 ≤ h * x / Real.exp 1 := (one_le_div  he0).mpr (by linarith)
      calc (1 : ℝ) ≤ h * x / Real.exp 1 := h1
        _ = h * x / (Real.exp 1 * Z) * Z := by
            rw [div_mul_eq_mul_div, mul_div_mul_right  _ _ hZne]
        _ ≤ β₁ * Z := by gcongr
    · calc β₁ * Z ≤ h * x * Z := by gcongr
        _ ≤ h * x * (Z ^ convexMeasureDef_830) ^ (c' + 1) := by
            gcongr
            rw [← pow_mul]
            exact le_self_pow₀ val_fld_588 (Nat.mul_ne_zero h_ne_zero_hyp_528 (by omega))
        _ ≤ _ := hP

end ArtinDedekindLSeries.ArtinGaloisNs3036
