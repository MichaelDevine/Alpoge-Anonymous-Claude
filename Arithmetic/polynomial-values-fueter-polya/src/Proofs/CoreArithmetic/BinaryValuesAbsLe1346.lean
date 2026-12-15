module
public import Proofs.CoreArithmetic.CoreArithmeticNs1676CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1676CoreArithmeticAbs

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
namespace CoreArithmeticNs1676

theorem abs_le_lem_1346 {x y : ℤ} (h : x ≠ y) : (1 : ℝ) ≤ |(x : ℝ) - y| := by
  have h' : (1 : ℤ) ≤ |x - y| := Int.one_le_abs (sub_ne_zero.mpr h)
  have h'' : (1 : ℝ) ≤ ((|x - y| : ℤ) : ℝ) := by exact_mod_cast h'
  simpa using h''

theorem norm_abs_le_of_matrix_lem_6 {q₀ q₁ q₂ a b X : ℝ} (ha : 1 ≤ |a|) (hb : 1 ≤ |b|) (hab : 1 ≤ |a - b|)
    (h₀ : |q₀| ≤ X) (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X)
    (h₂ : |q₀ + q₁ * b + q₂ * b ^ 2| ≤ |b| * X) : |q₂| ≤ 3 * X := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; norm_num at hb
  have h_eq_hyp_1056 : a - b ≠ 0 := by intro h; rw [h] at hab; norm_num at hab
  have h_ne_zero_hyp_1482 : b - a ≠ 0 := by intro h; apply h_eq_hyp_1056; linarith
  have coreArithmeticDef_2274 : q₂ = q₀ / (a * b) + (q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b)) +
      (q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a)) := by
    field_simp
    ring
  have t₀ : |q₀ / (a * b)| ≤ X := by
    rw [abs_div, abs_mul]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)).trans h₀
  have t₁ : |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| ≤ X := by
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hab (mul_nonneg hX (abs_nonneg a))
    linarith
  have t₂ : |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| ≤ X := by
    have hba : 1 ≤ |b - a| := by rwa [abs_sub_comm]
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hba (mul_nonneg hX (abs_nonneg b))
    linarith
  rw [coreArithmeticDef_2274]
  calc _ ≤ |q₀ / (a * b)| + |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| +
        |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| := abs_add_three _ _ _
    _ ≤ 3 * X := by linarith

theorem abs_le_lem_262 {q₀ q₁ q₂ a X : ℝ} (ha : 1 ≤ |a|) (h₀ : |q₀| ≤ X)
    (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X) : |q₁| ≤ 2 * X + |q₂| * |a| := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have coreArithmeticDef_2274 : q₁ * a = (q₀ + q₁ * a + q₂ * a ^ 2) - q₀ - q₂ * a ^ 2 := by ring
  have h : |q₁| * |a| ≤ |a| * X + X + |q₂| * |a| ^ 2 := by
    rw [← abs_mul, coreArithmeticDef_2274]
    calc _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2 - q₀| + |q₂ * a ^ 2| := abs_sub _ _
      _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2| + |q₀| + |q₂ * a ^ 2| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_pow]; linarith
  have ha0 : 0 < |a| := by linarith
  have h_step_hyp_5936 : X ≤ |a| * X := le_mul_of_one_le_left hX ha
  have h' : |q₁| * |a| ≤ (2 * X + |q₂| * |a|) * |a| := by nlinarith
  exact le_of_mul_le_mul_right h' ha0

theorem abs_le_lem_850 {γ : ℕ → ℕ → ℝ} (hγ : CombinatoricsGraphNs552 γ 48) {r e : ℝ} (he : 0 < e) (K₂ : ℝ)
    (hK₂ : 1 ≤ K₂) : ∃ val_fld_1698 : ℝ, 0 ≤ val_fld_1698 ∧ ∀ s u₀ v₀ a b : ℝ, 1 ≤ s → PolynomialRingsNs2160 e s u₀ v₀ →
      |sumDef_454 (polynomialRingsDef_684 r + γ) u₀ v₀| ≤ s ^ 27 →
      |sumDef_454 (polynomialRingsDef_684 r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 → 1 ≤ |a| → |a| ≤ s ^ 12 →
      |b| ≤ K₂ * |a| * s ^ 6 →
      |absDef_358 (polynomialRingsDef_684 r + γ) 1 0 u₀ v₀ * a + absDef_358 (polynomialRingsDef_684 r + γ) 0 1 u₀ v₀ * b| ≤
        val_fld_1698 * a ^ 2 * s ^ 30 := by
  have hW : CombinatoricsGraphNs552 (polynomialRingsDef_684 r + γ) 54 := (polynomial_rings_eq_lem_5786 r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  set C : ℝ := 20 * cardSuppSumDef (polynomialRingsDef_684 r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 with hC
  have val_fld_5594 : 0 ≤ C := by have := abs_le_lem_1102 (polynomialRingsDef_684 r + γ); positivity
  refine ⟨C + 2, by linarith, ?_⟩
  intro s u₀ v₀ a b hs prod_prop_lem h0 h1 polynomial_rings_lt_lem_106 ha hb
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at polynomial_rings_lt_lem_106
  have h_card_lt_hyp_24 : 0 < |a| := by linarith
  obtain ⟨hu, core_arithmetic_eq_lem_15176⟩ := prod_prop_lem.norm_abs_le_of_card_lem he hs
  have hm : |b / a| ≤ K₂ * s ^ 6 := by
    rw [abs_div, div_le_iff₀ h_card_lt_hyp_24]
    linarith
  have key := abs_le_lem_1660 hW (N := 2) (by norm_num) hK hK₂ hs hu core_arithmetic_eq_lem_15176 hm ha
  rw [combinatorics_graph_eq_lem_3472, div_mul_cancel₀ b ha0] at key
  norm_num at key
  have matrixLinearDef_1242 :
      (absDef_358 (polynomialRingsDef_684 r + γ) 1 0 u₀ v₀
          + absDef_358 (polynomialRingsDef_684 r + γ) 0 1 u₀ v₀ * (b / a)) * a
        = absDef_358 (polynomialRingsDef_684 r + γ) 1 0 u₀ v₀ * a
          + absDef_358 (polynomialRingsDef_684 r + γ) 0 1 u₀ v₀ * b := by
    field_simp
  rw [matrixLinearDef_1242] at key
  have hCe : 20 * cardSuppSumDef (polynomialRingsDef_684 r + γ) * (1 + e⁻¹) ^ 7 * K₂ ^ 3 = C := by rw [hC, one_div]
  rw [hCe] at key
  have matrix_linear_eq_lem_2406 : 1 ≤ a ^ 2 := by nlinarith [sq_abs a]
  have h_le_hyp_13080 : s ^ 27 ≤ a ^ 2 * s ^ 30 := by
    calc s ^ 27 ≤ s ^ 30 := pow_le_pow_right₀ hs (by norm_num)
      _ ≤ a ^ 2 * s ^ 30 := le_mul_of_one_le_left (by positivity) matrix_linear_eq_lem_2406
  rw [abs_le] at key h0 h1 ⊢
  constructor <;> nlinarith [key.1, key.2, h0.1, h0.2, h1.1, h1.2]

theorem det_abs_le_of_matrix_lem_4 {a a' b b' h_step_hyp_14076 h_step_hyp_56600 val_fld_1698 c s r e : ℝ} (hs : 0 < s) (h_le_hyp_14860 : 0 ≤ val_fld_1698)
    (core_arithmetic_eq_of_has_deriv_lem_2 : 0 < r * e ^ 2) (h₁ : |h_step_hyp_14076 * a + h_step_hyp_56600 * b| ≤ val_fld_1698 * a ^ 2 * s ^ 30)
    (h₂ : |h_step_hyp_14076 * a' + h_step_hyp_56600 * b'| ≤ val_fld_1698 * a' ^ 2 * s ^ 30) (hT : r * e ^ 2 * s ^ 36 ≤ |h_step_hyp_56600|)
    (ha : |a| ≤ c * s ^ 2) (ha' : |a'| ≤ c * s ^ 2) (hc : 2 * val_fld_1698 * c ^ 3 ≤ r * e ^ 2 / 2) :
    |a * b' - a' * b| ≤ 1 / 2 := by
  have diff_det_eq_of_matrix_lem_6 : (a * b' - a' * b) * h_step_hyp_56600 =
      a * (h_step_hyp_14076 * a' + h_step_hyp_56600 * b') - a' * (h_step_hyp_14076 * a + h_step_hyp_56600 * b) := by ring
  have h_le_hyp_9928 : 0 ≤ c * s ^ 2 := (abs_nonneg a).trans ha
  have e₁ : a' ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a']; gcongr
  have e₂ : a ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a]; gcongr
  have h_abs_le_hyp_2 : |a| * a' ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a| * a' ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have h_abs_le_hyp_244 : |a'| * a ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a'| * a ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have k₁ : |a * b' - a' * b| * |h_step_hyp_56600| ≤ 2 * val_fld_1698 * c ^ 3 * s ^ 36 := by
    rw [← abs_mul, diff_det_eq_of_matrix_lem_6]
    calc _ ≤ |a * (h_step_hyp_14076 * a' + h_step_hyp_56600 * b')| + |a' * (h_step_hyp_14076 * a + h_step_hyp_56600 * b)| := abs_sub _ _
      _ ≤ |a| * (val_fld_1698 * a' ^ 2 * s ^ 30) + |a'| * (val_fld_1698 * a ^ 2 * s ^ 30) := by
          rw [abs_mul, abs_mul]; gcongr
      _ = val_fld_1698 * s ^ 30 * (|a| * a' ^ 2 + |a'| * a ^ 2) := by ring
      _ ≤ val_fld_1698 * s ^ 30 * (c ^ 3 * s ^ 6 + c ^ 3 * s ^ 6) := by gcongr
      _ = 2 * val_fld_1698 * c ^ 3 * s ^ 36 := by ring
  have k₂ : |a * b' - a' * b| * (r * e ^ 2 * s ^ 36) ≤ (1 / 2) * (r * e ^ 2 * s ^ 36) := by
    calc _ ≤ |a * b' - a' * b| * |h_step_hyp_56600| := by gcongr
      _ ≤ 2 * val_fld_1698 * c ^ 3 * s ^ 36 := k₁
      _ ≤ (r * e ^ 2 / 2) * s ^ 36 := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right k₂ (by positivity)

theorem abs_le_lem_1494 {H₀ H₁ H₂ p₁ p₂ a a' c s C₃ : ℝ} (hs : 1 ≤ s) (hc1 : c ≤ 1) (h_lt_hyp_1176 : 0 ≤ C₃)
    (polynomial_rings_lt_lem_106 : 1 ≤ |a|) (h_le_hyp_6916 : 1 ≤ |a'|) (prop_fld_1970 : 1 ≤ |a - a'|) (ha : |a| ≤ c * s ^ 2)
    (ha' : |a'| ≤ c * s ^ 2) (h₀ : |H₀| ≤ s ^ 27) (h₁ : |H₁| ≤ s ^ 27) (h₂ : |H₂| ≤ s ^ 27)
    (j₁ : |H₁ - (H₀ + p₁ * a + p₂ * a ^ 2)| ≤ C₃ * |a| ^ 3 * s ^ 18)
    (j₂ : |H₂ - (H₀ + p₁ * a' + p₂ * a' ^ 2)| ≤ C₃ * |a'| ^ 3 * s ^ 18)
    (h_le_hyp_10968 : 5 * (1 + C₃) ≤ s) : |p₁| ≤ s ^ 33 ∧ |p₂| ≤ 3 * ((1 + C₃) * s ^ 27) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = s ^ 27 + C₃ * s ^ 22 := ⟨_, rfl⟩
  have hq : ∀ t H : ℝ, 1 ≤ |t| → |t| ≤ c * s ^ 2 → |H| ≤ s ^ 27 →
      |H - (H₀ + p₁ * t + p₂ * t ^ 2)| ≤ C₃ * |t| ^ 3 * s ^ 18 →
      |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |t| * X := by
    intro t H core_arithmetic_eq_lem_1284 ht hH hj
    have primeSpectrumIdealPrimeDef : |t| ^ 2 ≤ s ^ 4 := by
      calc |t| ^ 2 ≤ (c * s ^ 2) ^ 2 := by gcongr
        _ ≤ (1 * s ^ 2) ^ 2 := by gcongr; linarith [abs_nonneg t]
        _ = s ^ 4 := by ring
    have hQ : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ s ^ 27 + C₃ * |t| ^ 3 * s ^ 18 := by
      have := abs_sub_abs_le_abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
      rw [sub_sub_cancel] at this
      have h' : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |H| + |H - (H₀ + p₁ * t + p₂ * t ^ 2)| := by
        have := abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
        rwa [sub_sub_cancel] at this
      linarith
    have hst : s ^ 27 ≤ |t| * s ^ 27 := le_mul_of_one_le_left (by positivity) core_arithmetic_eq_lem_1284
    have hC : C₃ * |t| ^ 3 * s ^ 18 ≤ |t| * (C₃ * s ^ 22) := by
      calc C₃ * |t| ^ 3 * s ^ 18 = |t| * (C₃ * |t| ^ 2 * s ^ 18) := by ring
        _ ≤ |t| * (C₃ * s ^ 4 * s ^ 18) := by gcongr
        _ = |t| * (C₃ * s ^ 22) := by ring
    rw [hX]
    nlinarith
  have hq₁ := hq a H₁ polynomial_rings_lt_lem_106 ha h₁ j₁
  have hq₂ := hq a' H₂ h_le_hyp_6916 ha' h₂ j₂
  have h_step_hyp_61424 : |H₀| ≤ X := by
    have : 0 ≤ C₃ * s ^ 22 := by positivity
    linarith
  have hp₂ : |p₂| ≤ 3 * X := norm_abs_le_of_matrix_lem_6 polynomial_rings_lt_lem_106 h_le_hyp_6916 prop_fld_1970 h_step_hyp_61424 hq₁ hq₂
  have hp₁ : |p₁| ≤ 2 * X + |p₂| * |a| := abs_le_lem_262 polynomial_rings_lt_lem_106 h_step_hyp_61424 hq₁
  have hXs : X ≤ (1 + C₃) * s ^ 27 := by
    have : s ^ 22 ≤ s ^ 27 := pow_le_pow_right₀ hs (by norm_num)
    have : C₃ * s ^ 22 ≤ C₃ * s ^ 27 := by gcongr
    linarith
  have h_le_hyp_11940 : 0 ≤ X := (abs_nonneg _).trans h_step_hyp_61424
  refine ⟨?_, by linarith⟩
  have h_le_hyp_1842 : s ≤ s ^ 4 := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have hac : |a| ≤ s ^ 2 := by
    calc |a| ≤ c * s ^ 2 := ha
      _ ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
  have hX1 : X ≤ X * s ^ 2 := le_mul_of_one_le_right h_le_hyp_11940 (one_le_pow₀ hs)
  have hpa : |p₂| * |a| ≤ 3 * X * s ^ 2 := by
    calc |p₂| * |a| ≤ (3 * X) * s ^ 2 := by gcongr
      _ = 3 * X * s ^ 2 := by ring
  calc |p₁| ≤ 5 * X * s ^ 2 := by linarith
    _ ≤ 5 * ((1 + C₃) * s ^ 27) * s ^ 2 := by gcongr
    _ = (5 * (1 + C₃)) * s ^ 29 := by ring
    _ ≤ s ^ 4 * s ^ 29 := by gcongr; linarith
    _ = s ^ 33 := by ring

theorem abs_le_lem_62 {γ : ℕ → ℕ → ℝ} (hγ : CombinatoricsGraphNs552 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧ ∀ s u₀ v₀ a b a' b' : ℝ, s₀ ≤ s →
      PolynomialRingsNs2160 e s u₀ v₀ → PolynomialRingsNs2160 e s (u₀ + a) (v₀ + b) → PolynomialRingsNs2160 e s (u₀ + a') (v₀ + b') →
      |sumDef_454 (polynomialRingsDef_684 r + γ) u₀ v₀| ≤ s ^ 27 →
      |sumDef_454 (polynomialRingsDef_684 r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 →
      |sumDef_454 (polynomialRingsDef_684 r + γ) (u₀ + a') (v₀ + b')| ≤ s ^ 27 →
      1 ≤ |a| → 1 ≤ |a'| → 1 ≤ |a - a'| → |a| ≤ c * s ^ 2 → |a'| ≤ c * s ^ 2 →
      (|a * b' - a' * b| ≤ 1 / 2 → a * b' - a' * b = 0) → False := by
  obtain ⟨K₂, s₁, hK₂, hs₁, h_step_hyp_49996⟩ := abs_le_lem_2370 hγ hr he
  obtain ⟨s₃, hs₃, h_step_hyp_42908⟩ := abs_le_lem_148 hγ hr he
  obtain ⟨val_fld_1698, h_le_hyp_14860, matrixLinearDef_1242⟩ := abs_le_lem_850 hγ (r := r) he K₂ hK₂
  obtain ⟨κ, s₄, hκ, hs₄, h_le_hyp_4836⟩ := abs_le_lem_822 hγ hr he
  have hW : CombinatoricsGraphNs552 (polynomialRingsDef_684 r + γ) 54 := (polynomial_rings_eq_lem_5786 r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  obtain ⟨C₃, h_lt_hyp_1176⟩ : ∃ C : ℝ, C = 20 * cardSuppSumDef (polynomialRingsDef_684 r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 :=
    ⟨_, rfl⟩
  have h_le_hyp_5394 : 0 ≤ C₃ := by rw [h_lt_hyp_1176]; have := abs_le_lem_1102 (polynomialRingsDef_684 r + γ); positivity
  have core_arithmetic_eq_of_has_deriv_lem_2 : 0 < r * e ^ 2 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min 1 (r * e ^ 2 / (4 * (val_fld_1698 + 1))) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := hc ▸ min_le_left _ _
  have norm_le_lem_26 : c ≤ r * e ^ 2 / (4 * (val_fld_1698 + 1)) := hc ▸ min_le_right _ _
  have hc3 : 2 * val_fld_1698 * c ^ 3 ≤ r * e ^ 2 / 2 := by
    have h4 : 4 * (val_fld_1698 + 1) * c ≤ r * e ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at norm_le_lem_26; linarith
    have : c ^ 3 ≤ c := by
      calc c ^ 3 ≤ c ^ 1 := pow_le_pow_of_le_one hc0.le hc1 (by norm_num)
        _ = c := pow_one c
    calc 2 * val_fld_1698 * c ^ 3 ≤ 2 * val_fld_1698 * c := by gcongr
      _ ≤ 2 * (val_fld_1698 + 1) * c := by gcongr; linarith
      _ = (4 * (val_fld_1698 + 1) * c) / 2 := by ring
      _ ≤ r * e ^ 2 / 2 := by gcongr
  have h3 : 0 ≤ 3 * (1 + C₃) / κ := by positivity
  refine ⟨c, 1 + s₁ + s₃ + s₄ + 3 * (1 + C₃) / κ + 5 * (1 + C₃), hc0, by linarith, ?_⟩
  intro s u₀ v₀ a b a' b' hs hb₀ hb₁ hb₂ hv₀ hv₁ hv₂ polynomial_rings_lt_lem_106 h_le_hyp_6916 prop_fld_1970 ha ha' hD
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hcs : c * s ^ 2 ≤ s ^ 12 := by
    calc c * s ^ 2 ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
      _ ≤ s ^ 12 := pow_le_pow_right₀ hs1 (by norm_num)
  obtain ⟨hu, core_arithmetic_eq_lem_15176⟩ := hb₀.norm_abs_le_of_card_lem he hs1
  have finrank_le_lem_260 : |b| ≤ K₂ * |a| * s ^ 6 := by
    have := h_step_hyp_49996 s u₀ v₀ (u₀ + a) (v₀ + b) (by linarith) hb₀ hb₁ hv₀ hv₁ (by simpa using polynomial_rings_lt_lem_106)
      (by simpa using ha.trans hcs)
    simpa using this
  have h_eq_hyp_2604 : |b'| ≤ K₂ * |a'| * s ^ 6 := by
    have := h_step_hyp_49996 s u₀ v₀ (u₀ + a') (v₀ + b') (by linarith) hb₀ hb₂ hv₀ hv₂ (by simpa using h_le_hyp_6916)
      (by simpa using ha'.trans hcs)
    simpa using this
  have hl₁ := matrixLinearDef_1242 s u₀ v₀ a b hs1 hb₀ hv₀ hv₁ polynomial_rings_lt_lem_106 (ha.trans hcs) finrank_le_lem_260
  have hl₂ := matrixLinearDef_1242 s u₀ v₀ a' b' hs1 hb₀ hv₀ hv₂ h_le_hyp_6916 (ha'.trans hcs) h_eq_hyp_2604
  have hT := h_step_hyp_42908 s u₀ v₀ (by linarith) hb₀ hv₀
  have hD0 : a * b' - a' * b = 0 := hD (det_abs_le_of_matrix_lem_4 hs0 h_le_hyp_14860 core_arithmetic_eq_of_has_deriv_lem_2 hl₁ hl₂ hT ha ha' hc3)
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at polynomial_rings_lt_lem_106
  have h_card_lt_hyp_24 : 0 < |a| := by linarith
  obtain ⟨m, h_eq_hyp_2040⟩ : ∃ m : ℝ, m = b / a := ⟨_, rfl⟩
  have hmb : m * a = b := by rw [h_eq_hyp_2040]; exact div_mul_cancel₀ b ha0
  have h_le_hyp_12820 : m * a' = b' := by
    rw [h_eq_hyp_2040, div_mul_eq_mul_div, div_eq_iff ha0]; linarith
  have hm : |m| ≤ K₂ * s ^ 6 := by
    rw [h_eq_hyp_2040, abs_div, div_le_iff₀ h_card_lt_hyp_24]; linarith
  have j₁ := abs_le_lem_1660 hW (N := 3) (by norm_num) hK hK₂ hs1 hu core_arithmetic_eq_lem_15176 hm (ha.trans hcs)
  have j₂ := abs_le_lem_1660 hW (N := 3) (by norm_num) hK hK₂ hs1 hu core_arithmetic_eq_lem_15176 hm (ha'.trans hcs)
  rw [combinatorics_graph_eq_lem_712, hmb, ← h_lt_hyp_1176] at j₁
  rw [combinatorics_graph_eq_lem_712, h_le_hyp_12820, ← h_lt_hyp_1176] at j₂
  obtain ⟨hp₁, hp₂⟩ := abs_le_lem_1494 hs1 hc1 h_le_hyp_5394 polynomial_rings_lt_lem_106 h_le_hyp_6916 prop_fld_1970 ha ha' hv₀ hv₁ hv₂ j₁ j₂
    (by linarith)
  have hκs := h_le_hyp_4836 s u₀ v₀ m (by linarith) hb₀ hv₀ hp₁
  have h_le_hyp_13608 : 3 * (1 + C₃) / κ < s ^ 3 := by
    have : s ≤ s ^ 3 := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
    linarith
  rw [div_lt_iff₀ hκ] at h_le_hyp_13608
  have : 3 * ((1 + C₃) * s ^ 27) < κ * s ^ 30 := by
    calc 3 * ((1 + C₃) * s ^ 27) = 3 * (1 + C₃) * s ^ 27 := by ring
      _ < s ^ 3 * κ * s ^ 27 := by gcongr
      _ = κ * s ^ 30 := by ring
  linarith

theorem core_arithmetic_eq_zero_of_abs_lem_2 (x₁ y₁ x₂ y₂ : ℤ) (h : |(x₁ : ℝ) * y₂ - x₂ * y₁| ≤ 1 / 2) :
    (x₁ : ℝ) * y₂ - x₂ * y₁ = 0 := by
  have hc : ((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ) = (x₁ : ℝ) * y₂ - x₂ * y₁ := by push_cast; ring
  rw [← hc] at h ⊢
  by_contra coeff_ne_zero_of_val_lem
  have h0 : x₁ * y₂ - x₂ * y₁ ≠ 0 := by exact_mod_cast coeff_ne_zero_of_val_lem
  have h1 : (1 : ℝ) ≤ |((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  linarith

end CoreArithmeticNs1676

open CoreArithmeticNs1676 in
theorem core_arithmetic_eq_lem_21192 : IsInjSuppAbsExistsPred := by
  intro g r e hr he hg
  obtain ⟨c, s₀, hc, hs₀, H⟩ := abs_le_lem_62 (polynomial_rings_prop_of_supp_lem hg) (r := (r : ℝ)) (by exact_mod_cast hr) he
  refine ⟨c, s₀ ^ 12, hc, fun Y hY z hinj h_le_hyp_860 prod_prop_lem => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  simp only [not_exists, not_lt] at coeff_ne_zero_of_val_lem
  have h_mem_hyp_2608 : 0 ≤ Y := le_trans (by positivity) hY
  obtain ⟨s, h_step_hyp_2560⟩ : ∃ s : ℝ, s = Y ^ (1 / 12 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := h_step_hyp_2560 ▸ Real.rpow_nonneg h_mem_hyp_2608 _
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (n : ℕ) (x : ℝ), x = n / 12 → Y ^ x = s ^ n := by
    intro n x hx
    rw [h_step_hyp_2560, ← Real.rpow_natCast, ← Real.rpow_mul h_mem_hyp_2608, hx]
    congr 1
    ring
  have h_step_hyp_56956 : Y = s ^ 12 := by rw [← deriv_coeff_nat_deg_le_lem_6 12 1 (by norm_num), Real.rpow_one]
  have h_norm_lt_hyp_22 : Y ^ (1 / 6 : ℝ) = s ^ 2 := deriv_coeff_nat_deg_le_lem_6 2 _ (by norm_num)
  have h32 : Y ^ (3 / 2 : ℝ) = s ^ 18 := deriv_coeff_nat_deg_le_lem_6 18 _ (by norm_num)
  have h_step_hyp_47814 : Y ^ (9 / 4 : ℝ) = s ^ 27 := deriv_coeff_nat_deg_le_lem_6 27 _ (by norm_num)
  have hs : s₀ ≤ s := by
    rw [h_step_hyp_56956] at hY
    exact le_of_pow_le_pow_left₀ (by norm_num) hs0 hY
  rw [h_norm_lt_hyp_22] at h_le_hyp_860
  rw [h32, h_step_hyp_56956] at prod_prop_lem
  rw [h_step_hyp_47814] at coeff_ne_zero_of_val_lem
  have h_mem_hyp_784 : ∀ i, PolynomialRingsNs2160 e s ((z i).1 : ℝ) ((z i).2 : ℝ) := prod_prop_lem
  have zmodDef_48 : ∀ i, |sumDef_454 (polynomialRingsDef_684 r + mvpolyPolyCoeffDef_42 g) ((z i).1 : ℝ) ((z i).2 : ℝ)| ≤ s ^ 27 := by
    intro i
    rw [← matrix_linear_eq_lem_226 hg]
    exact coeff_ne_zero_of_val_lem i
  have hne' : ∀ i j : Fin 3, i ≠ j → (z i).1 ≠ (z j).1 := fun i j hij h => hij (hinj h)
  have hw : ∀ i j, |((z i).1 : ℝ) - (z j).1| ≤ c * s ^ 2 := fun i j =>
    abs_sub_le_iff.mpr ⟨h_le_hyp_860 i j, h_le_hyp_860 j i⟩
  refine H s ((z 0).1) ((z 0).2) (((z 1).1 : ℝ) - (z 0).1) (((z 1).2 : ℝ) - (z 0).2)
    (((z 2).1 : ℝ) - (z 0).1) (((z 2).2 : ℝ) - (z 0).2) hs (h_mem_hyp_784 0) ?_ ?_ (zmodDef_48 0) ?_ ?_
    (abs_le_lem_1346 (hne' 1 0 (by decide))) (abs_le_lem_1346 (hne' 2 0 (by decide)))
    ?_ (hw 1 0) (hw 2 0) ?_
  · convert h_mem_hyp_784 1 using 1 <;> ring
  · convert h_mem_hyp_784 2 using 1 <;> ring
  · convert zmodDef_48 1 using 3 <;> ring
  · convert zmodDef_48 2 using 3 <;> ring
  · convert abs_le_lem_1346 (hne' 1 2 (by decide)) using 2
    ring
  · intro h
    have := core_arithmetic_eq_zero_of_abs_lem_2 ((z 1).1 - (z 0).1) ((z 1).2 - (z 0).2) ((z 2).1 - (z 0).1)
      ((z 2).2 - (z 0).2)
    push_cast at this
    exact this h

end Arithmetic2.Deduction.BinaryValues
