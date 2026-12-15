module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs680
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs1278

section CoreArithmeticNs3810
variable {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem core_arithmetic_le_lem_6372 (h_le_hyp_14146 : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) : S ^ 10 ≤ wd := by
  have hS : (100 : ℝ) ≤ S := h_le_hyp_14146.artin_galois_eq_lem_2404.1
  have h_step_hyp_868 : 1 ≤ g.expDef_32 L := by
    unfold CoreArithmeticNs2422.expDef_32
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_14146.m_ge
  have h1 : S ^ 10 ≤ S ^ κ := pow_le_pow_right₀ (by linarith) h_le_hyp_14146.prop_fld_1102
  have h2 : S ^ κ ≤ (S * g.expDef_32 L) ^ κ :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) h_step_hyp_868) κ
  have h3 : g.β ≤ g.convexMeasureDef_266 L := by
    unfold CoreArithmeticNs2422.convexMeasureDef_266
    exact le_mul_of_one_le_right g.val_fld_5168.le h_step_hyp_868
  have h4 : g.convexMeasureDef_266 L ≤ g.convexMeasureDef_266 L * (m : ℝ) ^ (40 * κ + 2) :=
    le_mul_of_one_le_right (g.val_fld_5168.le.trans h3) (one_le_pow₀ hm1)
  linarith [h_le_hyp_14146.prop_fld_2196, h_le_hyp_14146.prop_fld_1486]

theorem artin_galois_le_of_card_lem_28 (h_le_hyp_14146 : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) {n q : ℕ}
    (hq : ConvexMeasureNs1712 κ ω m ℓ S wd n q) (ι : Type) [Fintype ι] [DecidableEq ι] :
    ArtinGaloisNs1154 ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  have hS : (100 : ℝ) ≤ S := h_le_hyp_14146.artin_galois_eq_lem_2404.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_14146.m_ge
  have h_deriv_hyp_20 := core_arithmetic_le_lem_6372 h_le_hyp_14146
  have hX : S ^ 11 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : S ^ 10 ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
      have h_eq_hyp_7906 : 0 < wd := lt_of_lt_of_le (by positivity) h_deriv_hyp_20
      have : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left h_eq_hyp_7906.le (one_le_pow₀ hm1)
      linarith
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := le_trans (one_le_pow₀ (by linarith)) hX
  have h_step_hyp_7792 : 8 * S ^ 40 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := by
    have h_step_hyp_48100 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ hX1 h_le_hyp_14146.prop_fld_1102
    have h_step_hyp_13094 : (S ^ 11) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 :=
      pow_le_pow_left₀ (by positivity) hX 10
    have h_le_hyp_13338 : (8 : ℝ) ≤ S ^ 70 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
    have : 8 * S ^ 40 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]
      calc 8 * S ^ 40 ≤ S ^ 70 * S ^ 40 := mul_le_mul_of_nonneg_right h_le_hyp_13338 (by positivity)
        _ = S ^ 110 := by ring
    linarith
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_le_hyp_14146.prop_fld_920]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [h_le_hyp_14146.prop_fld_1102] : κ ≠ 0)
    linarith [h_le_hyp_14146.prop_fld_428, h_le_hyp_14146.prop_fld_920]
  have diff_on_diff_exists_lem_8 : Real.log q ≤ S := by
    have h3 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [h_le_hyp_14146.prop_fld_920]) hℓ 2
      nlinarith
    have h4 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [h_le_hyp_14146.prop_fld_1102])
    linarith [hq.2, h_le_hyp_14146.prop_fld_1016]
  have hP : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
    intro P hP
    have := hq.1 P hP
    have h_mem_hyp_3346 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    nlinarith
  refine ⟨fun _ => ⟨diff_on_diff_exists_lem_8, fun P hP' => ?_⟩, hP⟩
  have h_dvd_hyp_98 := hP P hP'
  have h_mem_hyp_3346 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
  have h_le_hyp_13078 : S ^ 20 ≤ S ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
  show 4 * (P : ℝ) ^ n * S ^ 20 ≤ q
  have : 4 * (P : ℝ) ^ n * S ^ 20 ≤ 8 * (P : ℝ) ^ n * S ^ 40 := by
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  linarith

theorem core_arithmetic_prop_lem_1334 (h_le_hyp_14146 : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) {κ' n q : ℕ} (hκ : κ' ≤ κ)
    (hq : ConvexMeasureNs1712 κ ω m ℓ S wd n q) : ConvexMeasureNs1712 κ' ω m ℓ S wd n q := by
  have hS : (100 : ℝ) ≤ S := h_le_hyp_14146.artin_galois_eq_lem_2404.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_14146.m_ge
  have h_deriv_hyp_20 := core_arithmetic_le_lem_6372 h_le_hyp_14146
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have h1 : (1 : ℝ) ≤ wd := le_trans (one_le_pow₀ (by linarith)) h_deriv_hyp_20
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le h2 h1
    nlinarith
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hκ) (by positivity)

theorem core_arithmetic_prop_lem_3564 (h_le_hyp_14146 : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) {q : ℕ}
    (hq : ConvexMeasureNs1712 κ ω m ℓ S wd (2 * m) q) : ConvexMeasureNs1712 κ ω m ℓ S wd 1 q := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_14146.m_ge
  have hm : 1 ≤ 2 * m := by
    have : 1 ≤ m := by exact_mod_cast hm1
    omega
  have hS : (100 : ℝ) ≤ S := h_le_hyp_14146.artin_galois_eq_lem_2404.1
  have h_eq_hyp_7906 : 0 < wd := lt_of_lt_of_le (by positivity) (core_arithmetic_le_lem_6372 h_le_hyp_14146)
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (le_trans (by norm_num) (ω.prop_fld_2172 P hP))
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hP1 hm)
    (pow_nonneg (by positivity) _)

theorem core_arithmetic_le_lem_2934 (h_le_hyp_14146 : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) {e : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ ((m : ℝ) ^ 30)⁻¹) :
    (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 3 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S ≤ 1 ∧
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 + 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 *
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e) * (2 * m * ℓ) ≤
        (((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2 := by
  have hx : (10 : ℝ) ^ 6 ≤ m := h_le_hyp_14146.m_ge
  have hx0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hx
  have hx1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hx
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have hA := h_le_hyp_14146.core_arithmetic_le_lem_2526
  have h_le_hyp_14602 : (m : ℝ) ^ 30 ≤ S := le_trans (pow_le_pow_right₀ hx1 (by linarith [h_le_hyp_14146.prop_fld_1102])) h_le_hyp_14146.prop_fld_1016
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_le_hyp_14146.prop_fld_920]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [h_le_hyp_14146.prop_fld_1102] : κ ≠ 0)
    linarith [h_le_hyp_14146.prop_fld_428, h_le_hyp_14146.prop_fld_920]
  have h_step_hyp_7750 : 0 ≤ ℓ := by linarith [h_le_hyp_14146.prop_fld_920]
  set U : ℝ := ((m : ℝ) ^ 24)⁻¹ with hU
  have h_le_hyp_6554 : 0 ≤ U := by positivity
  have linear_recurrence_eq_lem_486 : (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ ≤ 2 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hA
      _ = 2 * U * (m : ℝ) ^ 30 := by rw [hU]; field_simp
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ h_ne_zero_hyp_1368 hA 2
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have linear_recurrence_eq_lem_500 : ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ ≤ 4 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := hA2
      _ ≤ 4 * (m : ℝ) ^ 14 := by
        have : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 14 := pow_le_pow_right₀ hx1 (by norm_num)
        linarith
      _ = 4 * U * (m : ℝ) ^ 38 := by rw [hU]; field_simp
  have h_le_hyp_5964 : ((m : ℝ) ^ 30)⁻¹ ≤ U := by
    rw [hU]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hx1 (by norm_num))
  have linear_recurrence_eq_lem_320 : 1 / S ≤ U := by
    rw [one_div]
    exact le_trans (inv_anti₀ (by positivity) h_le_hyp_14602) h_le_hyp_5964
  have hS0 : 0 ≤ 1 / S := by
    have : (0 : ℝ) < S := lt_of_lt_of_le (by positivity) h_le_hyp_14602
    positivity
  have h_step_hyp_27776 : U ≤ 1 / 100 := by
    rw [hU, inv_le_comm₀ (by positivity) (by norm_num)]
    calc ((1 : ℝ) / 100)⁻¹ = 100 := by norm_num
      _ ≤ (m : ℝ) := by linarith
      _ ≤ (m : ℝ) ^ 24 := le_self_pow₀ hx1 (by norm_num)
  have ha0 : 0 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by positivity
  have polynomial_rings_eq_lem_496 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ := by positivity
  have h_step_hyp_51168 : 3 / S = 3 * (1 / S) := by ring
  have h_le_hyp_4916 : 4 / S = 4 * (1 / S) := by ring
  refine ⟨by linarith, by linarith, by rw [h_step_hyp_51168]; linarith, by rw [h_le_hyp_4916]; linarith, ?_⟩
  set E := (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e with hE
  have h_le_hyp_14862 : E ≤ 16 * U := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have h_step_hyp_4904 : 0 ≤ E := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have h_step_hyp_21172 : 0 ≤ 2 * (m : ℝ) * ℓ := by positivity
  have hz : 2 * (m : ℝ) * ℓ ≤ 2 * (m : ℝ) * m := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have hB0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 := by positivity
  have step : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 * E * (2 * m * ℓ) ≤
      10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) := by
    have h1 : (((2 : ℝ) ^ h) ^ 2) ^ 2 ≤ ((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hA2 hB0
    have h2 := mul_le_mul h1 h_le_hyp_14862 h_step_hyp_4904 (by positivity)
    have h3 := mul_le_mul h2 hz h_step_hyp_21172 (by positivity)
    nlinarith
  have h_card_le_hyp_212 : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) =
      ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) := by
    rw [hU]; field_simp; norm_num
  have h_le_hyp_12986 : 2560000 * ((m : ℝ) ^ 10)⁻¹ ≤ ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 6)
    calc (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := this
      _ = ((m : ℝ) ^ 4)⁻¹ * (m : ℝ) ^ 10 := by field_simp
  have hsq : (((m : ℝ) ^ 2)⁻¹) ^ 2 = ((m : ℝ) ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
  rw [hsq]
  have : ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hB0
  nlinarith

theorem core_arithmetic_le_lem_140 (h_le_hyp_14146 : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + 3 * S ^ 30 ≤ G ∧
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + S ^ 31 ≤
        ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3) ∧
      (((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ ω.Λ := by
  have hS : (100 : ℝ) ≤ S := h_le_hyp_14146.artin_galois_eq_lem_2404.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_14146.m_ge
  have h_le_hyp_13276 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_le_hyp_14146.prop_fld_920]
  have hκ := h_le_hyp_14146.prop_fld_1102
  have h_step_hyp_868 : 1 ≤ g.expDef_32 L := by
    unfold CoreArithmeticNs2422.expDef_32
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have hk : S ^ 10 ≤ (k : ℝ) := le_trans (pow_le_pow_right₀ (by linarith) hκ) h_le_hyp_14146.artin_galois_le_lem_1336
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ (by linarith)) hk
  have h_step_hyp_19120 : S ^ 11 ≤ (k : ℝ) * S := by
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ (k : ℝ) * S := mul_le_mul_of_nonneg_right hk (by linarith)
  have h_le_hyp_14636 : (1 : ℝ) ≤ (k : ℝ) * S := le_trans (one_le_pow₀ (by linarith)) h_step_hyp_19120
  have hβ : S ^ 31 ≤ g.β := by
    have h1 : (S ^ 11) ^ 10 ≤ ((k : ℝ) * S) ^ 10 := pow_le_pow_left₀ (by positivity) h_step_hyp_19120 10
    have h2 : ((k : ℝ) * S) ^ 10 ≤ ((k : ℝ) * S) ^ κ := pow_le_pow_right₀ h_le_hyp_14636 hκ
    have h3 : ((k : ℝ) * S) ^ κ ≤ (k : ℝ) * ((k : ℝ) * S) ^ κ :=
      le_mul_of_one_le_left (by positivity) schemes_curves_mem_lem_272
    have h4 : S ^ 31 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [h_le_hyp_14146.prop_fld_1894]
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hj : g.β ≤ g.convexMeasureDef_266 L := by
    unfold CoreArithmeticNs2422.convexMeasureDef_266
    exact le_mul_of_one_le_right g.val_fld_5168.le h_step_hyp_868
  have hj1 : (1 : ℝ) ≤ g.convexMeasureDef_266 L := le_trans h_le_hyp_2972 hj
  have h_step_hyp_29518 : g.convexMeasureDef_266 L ≤ wd := le_trans
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)) h_le_hyp_14146.prop_fld_1486
  have h_le_hyp_6924 : S ^ 31 ≤ wd := by linarith
  have h_step_hyp_41892 : (1 : ℝ) ≤ wd := by linarith
  have h_le_hyp_716 : (m : ℝ) ^ 12 ≤ wd := by
    have h1 : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ (40 * κ + 2) := pow_le_pow_right₀ hm1 (by omega)
    have h2 : (m : ℝ) ^ (40 * κ + 2) ≤ g.convexMeasureDef_266 L * (m : ℝ) ^ (40 * κ + 2) :=
      le_mul_of_one_le_left (by positivity) hj1
    linarith [h_le_hyp_14146.prop_fld_1486]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    have := pow_le_pow_left₀ (by positivity) h_le_hyp_14146.core_arithmetic_le_lem_2526 2
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := this
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have hP1 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ h_le_hyp_13276
  have h_step_hyp_1450 : (200 * ℓ) ^ κ ≤ (m : ℝ) := h_le_hyp_14146.prop_fld_428
  have hc3 : (11 : ℝ) ≤ (200 * ℓ) ^ 3 := by
    have h4 : (40000 : ℝ) ≤ 200 * ℓ := by linarith [h_le_hyp_14146.prop_fld_920]
    have h5 := pow_le_pow_left₀ (by norm_num) h4 3
    norm_num at h5
    linarith
  set A : ℝ := (2 : ℝ) ^ h with h_step_hyp_60346
  set M : ℝ := (m : ℝ) * wd with h_step_hyp_22732
  set CoreArithmeticNs1482 : ℝ := (200 * ℓ) ^ κ with h_step_hyp_50440
  have hM1 : wd ≤ M := le_mul_of_one_le_left (by linarith) hm1
  have h_step_hyp_61424 : 0 ≤ A ^ 2 * m * M * CoreArithmeticNs1482 := by positivity
  have hX1 : A * (A * m * M * CoreArithmeticNs1482) = A ^ 2 * m * M * CoreArithmeticNs1482 := by ring
  have h_le_hyp_13834 : A * (A * (5 * (m * M) * CoreArithmeticNs1482)) = 5 * (A ^ 2 * m * M * CoreArithmeticNs1482) := by ring
  have h_eq_hyp_7688 : (1 : ℝ) ≤ m * CoreArithmeticNs1482 := one_le_mul_of_one_le_of_one_le hm1 hP1
  have h_le_hyp_15022 : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA1
  have h_mem_hyp_2498 : A ^ 2 * M ≤ A ^ 2 * m * M * CoreArithmeticNs1482 := by
    have : A ^ 2 * m * M * CoreArithmeticNs1482 = A ^ 2 * M * (m * CoreArithmeticNs1482) := by ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) h_eq_hyp_7688
  have val_fld_5182 : M ≤ A ^ 2 * m * M * CoreArithmeticNs1482 := le_trans (le_mul_of_one_le_left (by positivity) h_le_hyp_15022) h_mem_hyp_2498
  have h_dvd_hyp_166 : S ^ 31 ≤ A ^ 2 * m * M * CoreArithmeticNs1482 := by linarith
  have hXm : A ^ 2 * m * M * CoreArithmeticNs1482 ≤ 4 * (m : ℝ) ^ 15 * wd := by
    have h1 : A ^ 2 * m * M * CoreArithmeticNs1482 ≤ (4 * (m : ℝ) ^ 12) * m * M * m := by
      have hmM : (0 : ℝ) ≤ m * M := by positivity
      calc A ^ 2 * m * M * CoreArithmeticNs1482 = A ^ 2 * (m * M) * CoreArithmeticNs1482 := by ring
        _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) * m := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hA2 hmM)       h_step_hyp_1450 (by positivity) (by positivity)
        _ = (4 * (m : ℝ) ^ 12) * m * M * m := by ring
    calc A ^ 2 * m * M * CoreArithmeticNs1482 ≤ (4 * (m : ℝ) ^ 12) * m * M * m := h1
      _ = 4 * (m : ℝ) ^ 15 * wd := by rw [h_step_hyp_22732]; ring
  have h_eq_hyp_5878 : (200 * ℓ) ^ (κ + 3) = CoreArithmeticNs1482 * (200 * ℓ) ^ 3 := by rw [h_step_hyp_50440, pow_add]
  refine ⟨?_, ?_, ?_⟩
  ·
    have val_fld_2938 : 256 * (m : ℝ) ^ 15 * wd ≤ G := by
      have h_le_hyp_7358 : (m : ℝ) ^ 7 ≤ wd ^ 3 := by
        have : wd ≤ wd ^ 3 := le_self_pow₀ h_step_hyp_41892 (by norm_num)
        have : (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 12 := pow_le_pow_right₀ hm1 (by norm_num)
        linarith
      have : 256 * (m : ℝ) ^ 15 * wd ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
        have e : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by ring
        rw [e]
        have e2 : 256 * (m : ℝ) ^ 15 * wd = 256 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left h_le_hyp_7358 (by positivity)
      linarith [h_le_hyp_14146.prop_fld_36]
    have val_fld_4718 : 12 * S ^ 31 ≤ G := by
      have h_eq_hyp_1574 : (12 : ℝ) ≤ S ^ 19 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
      have : 12 * S ^ 31 ≤ S ^ 50 := by
        calc 12 * S ^ 31 ≤ S ^ 19 * S ^ 31 := mul_le_mul_of_nonneg_right h_eq_hyp_1574 (by positivity)
          _ = S ^ 50 := by ring
      linarith [h_le_hyp_14146.artin_galois_eq_lem_2404.2.1]
    have h_le_hyp_4444 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [hX1, h_le_hyp_13834]
    nlinarith
  ·
    rw [hX1, h_le_hyp_13834, h_eq_hyp_5878]
    have : 11 * (A ^ 2 * m * M * CoreArithmeticNs1482) ≤ A ^ 2 * m * M * (CoreArithmeticNs1482 * (200 * ℓ) ^ 3) := by
      have e : A ^ 2 * m * M * (CoreArithmeticNs1482 * (200 * ℓ) ^ 3) = (A ^ 2 * m * M * CoreArithmeticNs1482) * (200 * ℓ) ^ 3 := by ring
      rw [e, mul_comm 11]
      exact mul_le_mul_of_nonneg_left hc3 h_step_hyp_61424
    linarith
  ·
    have h_step_hyp_32334 : (200 * ℓ) ^ (κ + 3) ≤ (m : ℝ) ^ 2 := by
      have h1 : (200 * ℓ) ^ (κ + 3) ≤ (200 * ℓ) ^ (κ + κ) := pow_le_pow_right₀ h_le_hyp_13276 (by omega)
      have h2 : (200 * ℓ) ^ (κ + κ) = CoreArithmeticNs1482 * CoreArithmeticNs1482 := by rw [h_step_hyp_50440, pow_add]
      have h3 : CoreArithmeticNs1482 * CoreArithmeticNs1482 ≤ (m : ℝ) * m := mul_le_mul h_step_hyp_1450 h_step_hyp_1450 (by positivity) (by positivity)
      nlinarith
    have hpr : A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ 4 * (m : ℝ) ^ 16 * wd := by
      calc A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ (4 * (m : ℝ) ^ 12) * m * M * (m : ℝ) ^ 2 := by
            apply mul_le_mul _ h_step_hyp_32334 (by positivity) (by positivity)
            have hmM : (0 : ℝ) ≤ m * M := by positivity
            calc A ^ 2 * m * M = A ^ 2 * (m * M) := by ring
              _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) := mul_le_mul_of_nonneg_right hA2 hmM
              _ = (4 * (m : ℝ) ^ 12) * m * M := by ring
        _ = 4 * (m : ℝ) ^ 16 * wd := by rw [h_step_hyp_22732]; ring
    have h_ne_zero_hyp_398 : 0 ≤ A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) := by positivity
    have hsq : (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ 16 * (m : ℝ) ^ 32 * wd ^ 2 := by
      calc (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ (4 * (m : ℝ) ^ 16 * wd) ^ 2 :=
            pow_le_pow_left₀ h_ne_zero_hyp_398 hpr 2
        _ = 16 * (m : ℝ) ^ 32 * wd ^ 2 := by ring
    have val_fld_588 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
      have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) h_step_hyp_41892
      nlinarith
    have IsConvexMeasureExistsPred82 : 16 * (m : ℝ) ^ 32 * wd ^ 2 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 := by
      have h_step_hyp_35968 : (m : ℝ) ^ 12 ≤ wd ^ 8 := le_trans h_le_hyp_716 (le_self_pow₀ h_step_hyp_41892 (by norm_num))
      have h_le_hyp_10120 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ (by linarith)
      have e : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 = 4 ^ 10 * ((m : ℝ) ^ 20 * wd ^ 2) * wd ^ 8 * S ^ 10 := by ring
      rw [e]
      have e2 : 16 * (m : ℝ) ^ 32 * wd ^ 2 = 16 * ((m : ℝ) ^ 20 * wd ^ 2) * (m : ℝ) ^ 12 * 1 := by ring
      rw [e2]
      have hb : (0 : ℝ) ≤ (m : ℝ) ^ 20 * wd ^ 2 := by positivity
      apply mul_le_mul _ h_le_hyp_10120 (by norm_num) (by positivity)
      apply mul_le_mul _ h_step_hyp_35968 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) hb
    have h_sqrt_le_hyp_14 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ val_fld_588 hκ
    linarith [h_le_hyp_14146.prop_fld_366]

end CoreArithmeticNs3810

end ConvexMeasureNs1278
end AnalyticZeroFree
