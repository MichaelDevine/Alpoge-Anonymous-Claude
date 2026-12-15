module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesAbelianHeightsNs136
public import Proofs.ArtinGalois.QuantitativeGaloisDegStruct
public import Proofs.ArtinGalois.QuantitativeConvexMeasureLog
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ArtinGalois.QuantitativeFinrankExistsGalois
public import Proofs.ArtinGalois.FieldArtinGaloisExistsPart3

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202.ArtinGaloisNs978

open AnalyticZeroFree AnalyticZeroFree.Field.Quantitative

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1032

theorem log_abs_le_lem_100 (B : ℝ) : ∀ᶠ x : ℝ in Filter.atTop, 2 * |B| * Real.log x ≤ x := by
  have h2 : (0 : ℝ) < 2 * |B| + 1 := by positivity
  have h := Real.isLittleO_log_id_atTop.bound (c := 1 / (2 * |B| + 1)) (by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  simp only [Real.norm_eq_abs, id, abs_of_nonneg hl, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
  have h3 : (2 * |B| + 1) * Real.log x ≤ x := by
    calc (2 * |B| + 1) * Real.log x ≤ (2 * |B| + 1) * (1 / (2 * |B| + 1) * x) :=
          mul_le_mul_of_nonneg_left hx h2.le
      _ = x := by field_simp
  nlinarith

theorem matrix_linear_le_lem_1692 {T : ℝ} (hT : 1 ≤ T) {i j : ℕ} (h : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ hT h

theorem matrix_log_prime_ne_lem (T : ℝ) (c : ℕ) : ((T ^ c)⁻¹ / T) ^ 4 = (T ^ ((c + 1) * 4))⁻¹ := by
  rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]

theorem abs_le_lem_8 {T x v : ℝ} (hT : 1 ≤ T) (h_step_hyp_16180 : x ≤ T) (a : ℕ) (core_arithmetic_eq_lem_15176 : v ≤ T ^ a * x) :
    v * T ≤ T ^ (a + 2) := by
  have h1 : T ^ a * x ≤ T ^ a * T := mul_le_mul_of_nonneg_left h_step_hyp_16180 (by positivity)
  calc v * T ≤ T ^ a * T * T := mul_le_mul_of_nonneg_right (core_arithmetic_eq_lem_15176.trans h1) (by linarith)
    _ = T ^ (a + 2) := by ring

end ArtinGaloisNs1032

theorem exp_le_lem_646 (w₀ : CombinatoricsGraphNs232 L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (h : ℝ),
      w.toConvexMeasureReductionNs = w₀.toConvexMeasureReductionNs ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → GaloisStruct6 w c B x sc h') ∧
      ∀ g : CoreArithmeticNs2422, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.ArtinGaloisNs2642 c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  classical
  obtain ⟨d, hd⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = 5 * c + c' + 4 := ⟨_, rfl⟩
  obtain ⟨cm, abs_eq_lem_1044⟩ : ∃ n : ℕ, n = c + c' := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (a + 2) * cm := ⟨_, rfl⟩
  obtain ⟨MatrixLinearNs618, h_le_hyp_5122⟩ : ∃ n : ℕ, n = (W + c) * 20 + W * c := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ n : ℕ, n = MatrixLinearNs618 + cm * (d + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c * (E + 3 * d * cm) + 1 := ⟨_, rfl⟩
  have val_fld_3716 : 1 ≤ W := by
    have : 0 < (a + 2) * cm := Nat.mul_pos (by omega) (by omega)
    omega
  have h_le_hyp_11598 : (W + c) * 20 ≤ MatrixLinearNs618 := by rw [h_le_hyp_5122]; exact le_add_right le_rfl
  have h_cont_hyp_88 : W * c ≤ MatrixLinearNs618 := by rw [h_le_hyp_5122]; exact le_add_left le_rfl
  have h_le_hyp_7008 : W ≤ MatrixLinearNs618 := (by omega : W ≤ (W + c) * 20).trans h_le_hyp_11598
  have hLE : MatrixLinearNs618 ≤ E := by rw [hE]; exact le_add_right le_rfl
  have h_le_hyp_12 : W ≤ E := h_le_hyp_7008.trans hLE
  have val_fld_2980 : c * cm * (3 * d) ≤ A := by rw [hA]; nlinarith [Nat.zero_le (c * E)]
  obtain ⟨B', C, val_fld_5594, h_step_hyp_14172⟩ := finrank_exists_of_galois_lem L (A := (A : ℝ)) (by exact_mod_cast (by omega : 0 < A))
  obtain ⟨h_step_hyp_61432, h_step_hyp_58504, h_step_hyp_58264, h_eq_hyp_9320⟩ := w₀.toConvexMeasureReductionNs.artin_galois_exists_lem_768 C
  let w₁ : CombinatoricsGraphNs232 L := { w₀ with artinGaloisDef_1328 := h_step_hyp_61432, m0 := h_step_hyp_58504, val_fld_6436 := h_eq_hyp_9320 }
  have hw₁ : C ≤ w₁.artinGaloisDef_1328 := h_step_hyp_58264
  obtain ⟨coreArithmeticDef_2398, hBt⟩ : ∃ r : ℝ, r = |B'| + 1 + ((c * a : ℕ) : ℝ) := ⟨_, rfl⟩
  have h_le_hyp_10226 : 0 ≤ coreArithmeticDef_2398 := by rw [hBt]; positivity
  refine ⟨coreArithmeticDef_2398, ?_⟩
  filter_upwards [h_step_hyp_14172 w₁ hw₁, ArtinGaloisNs1032.log_abs_le_lem_100 coreArithmeticDef_2398, Filter.eventually_ge_atTop (max 100 C),
    Real.tendsto_log_atTop.eventually_ge_atTop (max (w₁.artinGaloisDef_1328 ^ 10) (Real.log 2))] with x hx diff_on_diff_exists_lem_8 h_step_hyp_28552 h_log_hyp_534
  have h_le_hyp_1736 : (100 : ℝ) ≤ x := (le_max_left _ _).trans h_step_hyp_28552
  have hxC : C ≤ x := (le_max_right _ _).trans h_step_hyp_28552
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_log_le_hyp_260 : w₁.artinGaloisDef_1328 ^ 10 ≤ Real.log x := (le_max_left _ _).trans h_log_hyp_534
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ Real.log x := (le_max_right _ _).trans h_log_hyp_534
  have h_ne_zero_hyp_608 : 0 ≤ Real.log x := Real.log_nonneg hx1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = x ^ c := ⟨_, rfl⟩
  have h_step_hyp_16180 : x ≤ T := by rw [hT]; exact le_self_pow₀ hx1 (by omega)
  have val_fld_5822 : 1 ≤ T := hx1.trans h_step_hyp_16180
  have val_fld_2864 : 0 < T := by linarith
  have h_le_hyp_13692 : 100 ≤ T := h_le_hyp_1736.trans h_step_hyp_16180
  have h_le_hyp_8622 : x ^ 2 ≤ T := by rw [hT]; exact pow_le_pow_right₀ hx1 hc
  obtain ⟨ζ, hζ⟩ : ∃ z : ℝ, z = (T ^ cm)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have prop_fld_972 : 0 ≤ ζ := by rw [hζ]; exact inv_nonneg.2 (pow_pos val_fld_2864 _).le
  have h_step_hyp_60752 : x ^ (-((A : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [← hd]
    have core_arithmetic_exists_lem_828 : (0 : ℝ) < 3 * d := by positivity
    have matrix_linear_eq_lem_5150 : ((c * cm : ℕ) : ℝ) ≤ (A : ℝ) / (3 * d) := by
      rw [le_div_iff₀ core_arithmetic_exists_lem_828]; exact_mod_cast val_fld_2980
    calc x ^ (-((A : ℝ) / (3 * d))) ≤ x ^ (-((c * cm : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg matrix_linear_eq_lem_5150)
      _ = ζ := by rw [Real.rpow_neg hx0.le, Real.rpow_natCast, hζ, hT, pow_mul]
  obtain ⟨w', ω, Y, hH, prop_fld_2202, -, h_eq_hyp_9586, h_step_hyp_26046, h_step_hyp_31104, h_eq_hyp_4898, hΛ⟩ := hx ζ h_step_hyp_60752 hζ1
  rw [Real.rpow_natCast] at h_eq_hyp_9586
  rw [← hd] at hΛ
  have hxA : x ^ A = T ^ (E + 3 * d * cm) * x := by rw [hA, hT, ← pow_mul, pow_succ]
  have h_ne_zero_hyp_1558 : T ^ E ≤ T ^ (E + 3 * d * cm) := ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 (by omega)
  have hYE : T ^ E ≤ (Y : ℝ) :=
    calc T ^ E ≤ T ^ (E + 3 * d * cm) * x := h_ne_zero_hyp_1558.trans (le_mul_of_one_le_right (pow_pos val_fld_2864 _).le hx1)
      _ = x ^ A := hxA.symm
      _ ≤ Y := h_eq_hyp_9586
  have h_le_hyp_13590 : C * T ^ E ≤ (Y : ℝ) :=
    calc C * T ^ E ≤ x * T ^ (E + 3 * d * cm) := mul_le_mul hxC h_ne_zero_hyp_1558 (pow_pos val_fld_2864 _).le hx0.le
      _ = x ^ A := by rw [hxA]; ring
      _ ≤ Y := h_eq_hyp_9586
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y := (one_le_pow₀ val_fld_5822).trans hYE
  have h_mem_hyp_2608 : (0 : ℝ) < Y := by linarith
  have h_eq_hyp_8132 : T ^ MatrixLinearNs618 ≤ ω.Λ := by
    have hz : ζ ^ (d + 1) * T ^ E = T ^ MatrixLinearNs618 := by
      rw [hζ, hE, inv_pow, ← pow_mul, pow_add, mul_comm (T ^ MatrixLinearNs618), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ val_fld_2864.ne'), one_mul]
    calc T ^ MatrixLinearNs618 = ζ ^ (d + 1) * (C * T ^ E) / C := by
          rw [← hz, mul_div_assoc, mul_div_cancel_left₀ _ val_fld_5594.ne']
      _ ≤ ζ ^ (d + 1) * Y / C :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_13590 (pow_nonneg prop_fld_972 _)) val_fld_5594.le
      _ ≤ ω.Λ := hΛ
  have hce : (T ^ c)⁻¹ ≤ 1 / T := by
    rw [one_div]
    exact inv_anti₀ val_fld_2864 (by simpa using ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 (by omega : 1 ≤ c))
  have h_log_hyp_74 : Real.log (2 * (Y : ℝ)) ≤ coreArithmeticDef_2398 * Real.log x := by
    rw [Real.log_mul (by norm_num) h_mem_hyp_2608.ne']
    have h1 : Real.log Y ≤ B' * Real.log x := by
      have := Real.log_le_log h_mem_hyp_2608 h_step_hyp_26046
      rwa [Real.log_rpow hx0] at this
    have h2 : B' * Real.log x ≤ |B'| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) h_ne_zero_hyp_608
    have h3 : 0 ≤ ((c * a : ℕ) : ℝ) * Real.log x := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_608
    have h4 : coreArithmeticDef_2398 * Real.log x = |B'| * Real.log x + Real.log x + ((c * a : ℕ) : ℝ) * Real.log x := by
      rw [hBt]; ring
    linarith
  have hn : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by have := Nat.ceil_lt_add_one hx0.le; linarith
  have h_step_hyp_63368 : ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ T := by
    have h_log_le_hyp_1202 : 0 ≤ Real.log (2 * (Y : ℝ)) := Real.log_nonneg (by linarith)
    calc ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ (2 * x) * (coreArithmeticDef_2398 * Real.log x) :=
          mul_le_mul hn h_log_hyp_74 h_log_le_hyp_1202 (by linarith)
      _ = x * (2 * |coreArithmeticDef_2398| * Real.log x) := by rw [abs_of_nonneg h_le_hyp_10226]; ring
      _ ≤ x * x := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hx0.le
      _ = x ^ 2 := by ring
      _ ≤ T := h_le_hyp_8622
  let sc : CoreArithmeticNs3364 :=
    { ω := ω, n := ⌈x⌉₊, T := T, e := (T ^ c)⁻¹, τ := ((T ^ c)⁻¹ / T) ^ 4, G := T ^ W, lo := Y,
      Y := 2 * Y, computable_exists_lem_38 := h_eq_hyp_4898, core_arithmetic_le_lem_838 := Nat.ceil_pos.2 hx0, log_le_fld_60 := h_step_hyp_63368, artin_galois_le_lem_1846 := h_le_hyp_13692,
      polynomial_rings_le_lem_1844 := by simpa using ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 val_fld_3716, polynomial_rings_lt_lem_40 := inv_pos.2 (pow_pos val_fld_2864 c), tot_deg_le_lem_36 := hce,
      core_arithmetic_lt_lem_244 := pow_pos (div_pos (inv_pos.2 (pow_pos val_fld_2864 c)) val_fld_2864) 4, prop_fld_2020 := le_rfl,
      prop_fld_1558 := by
        rw [div_inv_eq_mul, ← pow_add, ← pow_mul]
        exact (ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 h_le_hyp_11598).trans h_eq_hyp_8132 }
  have h_step_hyp_43026 : ∀ v : ℝ, T ^ a ≤ v → v ≤ T ^ a * x → ∀ k : ℕ, k ≤ cm → (v * T) ^ k ≤ T ^ W := by
    intro v hv1 matrix_linear_eq_lem_4296 k hk
    have abs_sum_le_lem_246 : 0 ≤ v := (pow_pos val_fld_2864 a).le.trans hv1
    calc (v * T) ^ k ≤ (T ^ (a + 2)) ^ k :=
          pow_le_pow_left₀ (mul_nonneg abs_sum_le_lem_246 val_fld_2864.le) (ArtinGaloisNs1032.abs_le_lem_8 val_fld_5822 h_step_hyp_16180 a matrix_linear_eq_lem_4296) k
      _ = T ^ ((a + 2) * k) := by rw [← pow_mul]
      _ ≤ T ^ W := ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 (by rw [hW]; exact Nat.mul_le_mul_left _ hk)
  have h_val_ne_zero_hyp_4 : ∀ v : ℝ, T ^ a ≤ v → 100 * T * v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := by
    intro v hv1
    rw [ArtinGaloisNs1032.matrix_log_prime_ne_lem]
    have hp : 100 * T * T ^ ((c + 1) * 4) ≤ v := by
      calc 100 * T * T ^ ((c + 1) * 4) ≤ T * T * T ^ ((c + 1) * 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_hyp_13692 val_fld_2864.le) (pow_pos val_fld_2864 _).le
        _ = T ^ ((c + 1) * 4 + 2) := by ring
        _ ≤ T ^ a := ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 (by omega)
        _ ≤ v := hv1
    have abs_sum_le_lem_246 : 0 < v := lt_of_lt_of_le (pow_pos val_fld_2864 a) hv1
    rw [← div_eq_mul_inv, div_le_iff₀ abs_sum_le_lem_246, ← div_eq_inv_mul, le_div_iff₀ (pow_pos val_fld_2864 _)]
    linarith
  have h_lt_hyp_1350 : ∀ v : ℝ, T ^ a ≤ v → v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := fun v hv1 => by
    have := h_val_ne_zero_hyp_4 v hv1
    have abs_sum_le_lem_246 : 0 ≤ v⁻¹ := inv_nonneg.2 ((pow_pos val_fld_2864 a).le.trans hv1)
    have h2 : v⁻¹ ≤ 100 * T * v⁻¹ := by nlinarith
    linarith
  have h_step_hyp_52684 : ∀ k : ℕ, k ≤ cm → ζ ≤ (T ^ k)⁻¹ := fun k hk => by
    rw [hζ]; exact inv_anti₀ (pow_pos val_fld_2864 k) (ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 hk)
  have hfl : ⌊(Y : ℝ)⌋₊ = Y := Nat.floor_natCast Y
  have h_step_hyp_37880 : ∀ k : ℕ, k ≤ cm → w'.ArtinGaloisNs718 ω ⌊(Y : ℝ)⌋₊ (T ^ k)⁻¹ := fun k hk => by
    rw [hfl]; exact CombinatoricsGraphNs232.ArtinGaloisNs718.mono w' (h_step_hyp_52684 k hk) h_step_hyp_31104
  have h_eq_hyp_1162 : w'.artinGaloisDef_1328 ^ 10 ≤ Real.log x := by rw [prop_fld_2202]; exact h_log_le_hyp_260
  have hlo : (Y : ℝ) = ((⌊(Y : ℝ)⌋₊ : ℕ) : ℝ) := by rw [hfl]
  refine ⟨w', sc, T ^ a, hH, hT, rfl, rfl, one_le_pow₀ val_fld_5822, ?_, ?_, ?_⟩
  · rw [hT, ← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hBt]; linarith [abs_nonneg B'])
  · intro h' h_step_hyp_26740 h_log_height_hyp
    have deriv_coeff_nat_deg_le_lem_6 := h_step_hyp_43026 h' h_step_hyp_26740 h_log_height_hyp c (by omega)
    exact
      { artin_galois_le_lem_1846 := le_of_eq hT.symm
        n_eq := rfl
        tot_deg_le_lem_36 := le_rfl
        prop_fld_1580 := h_lt_hyp_1350 h' h_step_hyp_26740
        prop_fld_1028 := h_val_ne_zero_hyp_4 h' h_step_hyp_26740
        prop_fld_1688 := (ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 (by omega : c ≤ a)).trans h_step_hyp_26740
        convex_measure_le_lem_1784 := deriv_coeff_nat_deg_le_lem_6.trans ((ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 h_le_hyp_12).trans hYE)
        prop_fld_1558 := deriv_coeff_nat_deg_le_lem_6.trans ((ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 h_le_hyp_7008).trans h_eq_hyp_8132)
        prop_fld_1294 := hlo
        thin := CombinatoricsGraphNs232.ArtinGaloisNs718.core_arithmetic_exists_lem_36 w' (h_step_hyp_37880 c (by omega))
        artin_galois_le_lem_1012 := le_rfl
        log_le_fld_68 := h_log_hyp_74
        prop_fld_2206 := deriv_coeff_nat_deg_le_lem_6
        prop_fld_1084 := by
          show (T ^ W) ^ c ≤ ω.Λ
          rw [← pow_mul]
          exact (ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 h_cont_hyp_88).trans h_eq_hyp_8132
        val_fld_2066 := h_step_hyp_37880 c (by omega)
        artin_galois_le_lem_1856 := h_eq_hyp_1162 }
  · intro g hg1 hg2 hK matrix_linear_eq_lem_5150
    have deriv_coeff_nat_deg_le_lem_6 := h_step_hyp_43026 g.β hg1 hg2 c' (by omega)
    refine ⟨⟨⟨hK, matrix_linear_eq_lem_5150, (ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 (by omega : c' ≤ a)).trans hg1,
        deriv_coeff_nat_deg_le_lem_6.trans ((ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 h_le_hyp_12).trans hYE),
        deriv_coeff_nat_deg_le_lem_6.trans ((ArtinGaloisNs1032.matrix_linear_le_lem_1692 val_fld_5822 h_le_hyp_7008).trans h_eq_hyp_8132), hlo,
        CombinatoricsGraphNs232.ArtinGaloisNs718.core_arithmetic_exists_lem_36 w' (h_step_hyp_37880 c' (by omega)), le_rfl⟩, h_step_hyp_37880 c' (by omega), ?_⟩,
      deriv_coeff_nat_deg_le_lem_6, h_lt_hyp_1350 g.β hg1⟩
    calc w'.artinGaloisDef_1328 ^ 10 ≤ Real.log x := h_eq_hyp_1162
      _ ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
      _ ≤ T := h_step_hyp_16180

end ArtinDedekindLSeries.CoreArithmeticNs202.ArtinGaloisNs978
