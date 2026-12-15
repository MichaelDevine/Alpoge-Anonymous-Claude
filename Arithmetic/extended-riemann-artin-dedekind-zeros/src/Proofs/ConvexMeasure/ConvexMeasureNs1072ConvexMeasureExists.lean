module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure686

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1072

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

def IsConvexMeasureExistsPred80 : Prop :=
  ∀ C' : ℝ, ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {q₁ artinGaloisDef_686 q₂ : ℕ} [NeZero q₁] [NeZero artinGaloisDef_686] [NeZero q₂],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * artinGaloisDef_686 ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ artinGaloisDef_686 → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z →
    ∃ Q₂ Q MatrixLinearNs900 : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < MatrixLinearNs900 ∧
      4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 ∧ h * sc.T ^ 2 * Q₂ ≤ Q ∧ sc.T ^ C' * artinGaloisDef_686 ≤ Q ∧
      10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ ∧
      h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 ∧ Real.log MatrixLinearNs900 + Real.log h + 40 * Real.log sc.T ≤ US ∧ Real.log MatrixLinearNs900 ≤ US ∧
      2 * Real.log MatrixLinearNs900 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log artinGaloisDef_686 ∧ h_step_hyp_43606 ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      h_step_hyp_43606 ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      ∀ [NeZero MatrixLinearNs900], Nonempty (∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η))

private theorem exp_le_of_log_lem_8 {T Θ : ℝ} (hT : 1 ≤ T) (h_log_height_hyp_12 : Real.log T ≤ Θ) (k : ℕ) :
    T ^ k ≤ Real.exp (k * Θ) := by
  rw [← Real.exp_log (by linarith : (0 : ℝ) < T), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_log_height_hyp_12 k.cast_nonneg)

private theorem log_exp_le_lem_108 {x : ℝ} (hx : 0 ≤ x) :
    0 < ⌈Real.exp x⌉₊ ∧ Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) ∧ (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) ∧
      x ≤ Real.log ⌈Real.exp x⌉₊ ∧ Real.log ⌈Real.exp x⌉₊ ≤ x + 1 := by
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hlo : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hhi : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_add]
    nlinarith
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := lt_of_lt_of_le (Real.exp_pos x) hlo
  refine ⟨by exact_mod_cast hpos, hlo, hhi, ?_, ?_⟩
  · exact (Real.le_log_iff_exp_le hpos).mpr hlo
  · exact (Real.log_le_iff_le_exp hpos).mpr hhi

private theorem convex_measure_le_of_log_exp_lem_2 {T u Θ h τ Y Q : ℝ} {n : ℕ} (hT : 1 ≤ T) (h_log_height_hyp_12 : Real.log T ≤ Θ)
    (hY : Y ^ n ≤ Real.exp Θ) (hh : 0 < h) (h_le_hyp_12652 : h ≤ Real.exp u) (hτ : h⁻¹ ≤ τ) (hu : 100 ≤ u)
    (h_step_hyp_36694 : 100 * Θ ≤ u) (hQ : Real.exp (3 * u) ≤ Q) : 10 * Y ^ n * T ^ 2 ≤ τ * Q := by
  have h_le_hyp_4022 : 0 ≤ Real.log T := Real.log_nonneg hT
  have h_le_hyp_6660 : 0 ≤ Θ := le_trans h_le_hyp_4022 h_log_height_hyp_12
  have hT' := exp_le_of_log_lem_8 hT h_log_height_hyp_12 2
  have h_step_hyp_48100 : (10 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hA : 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := by
    calc 10 * Y ^ n * T ^ 2 ≤ 10 * Real.exp Θ * T ^ 2 := by gcongr
      _ ≤ Real.exp 3 * Real.exp Θ * Real.exp ((2 : ℕ) * Θ) := by gcongr
      _ = Real.exp (3 + Θ + (2 : ℕ) * Θ) := by simp only [Real.exp_add]
      _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have hinv : Real.exp (-u) ≤ h⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hh h_le_hyp_12652
  have h_ne_zero_hyp_604 : 0 ≤ Q := le_trans (Real.exp_pos _).le hQ
  calc 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := hA
    _ = Real.exp (-u) * Real.exp (3 * u) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ h⁻¹ * Q := by gcongr
    _ ≤ τ * Q := mul_le_mul_of_nonneg_right hτ h_ne_zero_hyp_604

private theorem exp_le_lem_548 (k : ℕ) : (4 : ℝ) ^ k ≤ Real.exp (2 * k) := by
  have h1 := Real.add_one_le_exp (1 : ℝ)
  have e2 : (4 : ℝ) ≤ Real.exp 2 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos 1).le
  calc (4 : ℝ) ^ k ≤ Real.exp 2 ^ k := pow_le_pow_left₀ (by norm_num) e2 k
    _ = Real.exp (2 * k) := by rw [← Real.exp_nat_mul, mul_comm]

private theorem exp_le_of_log_lem_18 {T u Θ Q : ℝ} {r' : ℕ} (hT : 1 ≤ T) (h_log_height_hyp_12 : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (h_step_hyp_36694 : 100 * Θ ≤ u) (hr' : (r' : ℝ) ≤ Θ) (h_ne_zero_hyp_604 : 0 ≤ Q) (hQ : Q ≤ Real.exp (6 * u + 1)) :
    (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q ≤ Real.exp (8 * u) := by
  have h4 := exp_le_lem_548 r'
  have hr1 : (r' : ℝ) + 1 ≤ Real.exp r' := by linarith [Real.add_one_le_exp (r' : ℝ)]
  have hT' := exp_le_of_log_lem_8 hT h_log_height_hyp_12 10
  calc (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q
      ≤ Real.exp (2 * r') * Real.exp r' * Real.exp ((10 : ℕ) * Θ) * Real.exp (6 * u + 1) := by
        gcongr
    _ = Real.exp (2 * r' + r' + (10 : ℕ) * Θ + (6 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (8 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

private theorem exp_le_of_log_lem_16 {T u Θ h Q : ℝ} (hT : 1 ≤ T) (h_log_height_hyp_12 : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (h_step_hyp_36694 : 100 * Θ ≤ u) (h_le_hyp_12652 : h ≤ Real.exp u) (h_ne_zero_hyp_604 : 0 ≤ Q) (hQ : Q ≤ Real.exp (3 * u + 1)) :
    h * T ^ 2 * Q ≤ Real.exp (6 * u) := by
  have hT' := exp_le_of_log_lem_8 hT h_log_height_hyp_12 2
  calc h * T ^ 2 * Q ≤ Real.exp u * Real.exp ((2 : ℕ) * Θ) * Real.exp (3 * u + 1) := by gcongr
    _ = Real.exp (u + (2 : ℕ) * Θ + (3 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (6 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

set_option maxHeartbeats 800000 in
private theorem core_arithmetic_lt_of_log_lem {T u Θ h τ Y z U US h_step_hyp_43606 zc C' : ℝ} {n r' q₁ artinGaloisDef_686 q₂ : ℕ}
    (hT : 1 ≤ T) (hu : 100 ≤ u) (h_step_hyp_36694 : 100 * Θ ≤ u) (h_log_height_hyp_12 : Real.log T ≤ Θ) (hr' : (r' : ℝ) ≤ Θ)
    (hz : z ≤ Θ) (h_le_hyp_6522 : h_step_hyp_43606 ≤ u) (h_step_hyp_36492 : Real.log h ≤ u) (hh : 0 < h) (hτ : h⁻¹ ≤ τ)
    (hY : Y ^ n ≤ Real.exp Θ) (hC : C' * Real.log T ≤ u) (hU : z + 20 * Real.log T + u ^ 2 ≤ U)
    (hUS : U + 30 * Real.log T ≤ US) (h_lt_hyp_562 : u ^ 4 = T ^ (1 / 1000 : ℝ)) (hq₁ : 1 ≤ q₁)
    (h_le_hyp_6364 : (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * artinGaloisDef_686 ≤ q₁) (h_step_hyp_51120 : (q₂ : ℝ) * T ^ 10 ≤ artinGaloisDef_686)
    (h_log_le_hyp_928 : zc ≤ Real.log q₂) (hq₂ : 1 ≤ q₂) (h_log_le_hyp_906 : Real.log q₁ ≤ z) :
    ∃ Q₂ Q MatrixLinearNs900 : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < MatrixLinearNs900 ∧
      4 ^ r' * (r' + 1) * T ^ 10 * Q ≤ MatrixLinearNs900 ∧ h * T ^ 2 * Q₂ ≤ Q ∧ T ^ C' * artinGaloisDef_686 ≤ Q ∧
      10 * Y ^ n * T ^ 2 ≤ τ * Q ∧ 10 * Y ^ n * T ^ 2 ≤ τ * Q₂ ∧
      h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 ∧ Real.log MatrixLinearNs900 + Real.log h + 40 * Real.log T ≤ US ∧ Real.log MatrixLinearNs900 ≤ US ∧
      2 * Real.log MatrixLinearNs900 ≤ T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log artinGaloisDef_686 ∧ h_step_hyp_43606 ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      h_step_hyp_43606 ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * T ^ 10 ≤ Q₂ := by
  have h_le_hyp_4022 : 0 ≤ Real.log T := Real.log_nonneg hT
  have h_le_hyp_7312 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  have h_step_hyp_21172 : 0 ≤ z := le_trans (Real.log_nonneg h_le_hyp_7312) h_log_le_hyp_906
  have h_le_hyp_6660 : 0 ≤ Θ := le_trans h_step_hyp_21172 hz
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hT
  have h_step_hyp_35472 : (1 : ℝ) ≤ (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ r' := one_le_pow₀ (by norm_num)
    have hr1 : (1 : ℝ) ≤ r' + 1 := by linarith [(r'.cast_nonneg : (0 : ℝ) ≤ r')]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have h_le_hyp_8374 : (0 : ℝ) ≤ artinGaloisDef_686 := Nat.cast_nonneg _
  have h_le_hyp_12026 : (artinGaloisDef_686 : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_left h_le_hyp_8374 h_step_hyp_35472) h_le_hyp_6364
  have h_step_hyp_60942 : (q₁ : ℝ) ≤ Real.exp z := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < q₁)]; exact Real.exp_le_exp.mpr h_log_le_hyp_906
  have h_le_hyp_898 : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have h_le_hyp_7474 : (q₂ : ℝ) ≤ artinGaloisDef_686 := le_trans (le_mul_of_one_le_right (by linarith) h_ne_zero_hyp_2010) h_step_hyp_51120
  have he : ∀ a b : ℝ, a ≤ b → Real.exp a ≤ Real.exp b := fun a b h => Real.exp_le_exp.mpr h
  have h_le_hyp_12652 : h ≤ Real.exp u := by rw [← Real.exp_log hh]; exact he _ _ h_step_hyp_36492
  obtain ⟨h_lt_hyp_440, h_lt_hyp_2098, h_le_hyp_14644, h_step_hyp_17262, h_step_hyp_52826⟩ := log_exp_le_lem_108 (x := 3 * u) (by linarith)
  obtain ⟨h_ne_zero_hyp_604, h_step_hyp_20778, h_log_le_hyp_132, h_step_hyp_7914, h_step_hyp_36188⟩ := log_exp_le_lem_108 (x := 6 * u) (by linarith)
  obtain ⟨h_ne_zero_hyp_1368, h_le_hyp_1210, h_log_le_hyp_80, h_step_hyp_4808, h_step_hyp_24548⟩ := log_exp_le_lem_108 (x := 8 * u) (by linarith)
  have hu2 : 10 * u ≤ u ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 10)]
  have h_le_hyp_12270 : u ^ 2 ≤ US := by linarith
  refine ⟨⌈Real.exp (3 * u)⌉₊, ⌈Real.exp (6 * u)⌉₊, ⌈Real.exp (8 * u)⌉₊, h_lt_hyp_440, h_ne_zero_hyp_604, h_ne_zero_hyp_1368, ?_, ?_, ?_, ?_, ?_,
    by linarith, ?_, by linarith, ?_, ?_, by linarith, ?_, by linarith, by linarith, ?_⟩
  · exact le_trans (exp_le_of_log_lem_18 hT h_log_height_hyp_12 hu h_step_hyp_36694 hr' (Nat.cast_nonneg _) h_log_le_hyp_132) h_le_hyp_1210
  · exact le_trans (exp_le_of_log_lem_16 hT h_log_height_hyp_12 hu h_step_hyp_36694 h_le_hyp_12652 (Nat.cast_nonneg _) h_le_hyp_14644) h_step_hyp_20778
  · have h_lt_hyp_1882 : T ^ C' ≤ Real.exp u := by
      rw [Real.rpow_def_of_pos (by linarith)]
      exact he _ _ (by linarith [mul_comm (Real.log T) C'])
    calc T ^ C' * (artinGaloisDef_686 : ℝ) ≤ Real.exp u * Real.exp z := by
          gcongr
          exact le_trans h_le_hyp_12026 h_step_hyp_60942
      _ = Real.exp (u + z) := by rw [Real.exp_add]
      _ ≤ Real.exp (6 * u) := he _ _ (by linarith)
      _ ≤ _ := h_step_hyp_20778
  · have h_le_hyp_3110 : Real.exp (3 * u) ≤ (⌈Real.exp (6 * u)⌉₊ : ℝ) := le_trans (he _ _ (by linarith)) h_step_hyp_20778
    exact convex_measure_le_of_log_exp_lem_2 hT h_log_height_hyp_12 hY hh h_le_hyp_12652 hτ hu h_step_hyp_36694 h_le_hyp_3110
  · exact convex_measure_le_of_log_exp_lem_2 hT h_log_height_hyp_12 hY hh h_le_hyp_12652 hτ hu h_step_hyp_36694 h_lt_hyp_2098
  · linarith
  · have h_le_hyp_14518 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hu3 : 20 * u ≤ u ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 20)]
    rw [← h_lt_hyp_562]
    linarith
  · exact le_trans h_log_le_hyp_928 (Real.log_le_log (by linarith) h_le_hyp_7474)
  · have hl : Real.log q₂ ≤ z :=
      le_trans (Real.log_le_log (by linarith) (le_trans h_le_hyp_7474 h_le_hyp_12026)) h_log_le_hyp_906
    linarith
  · calc (q₂ : ℝ) * T ^ 10 ≤ artinGaloisDef_686 := h_step_hyp_51120
      _ ≤ Real.exp z := le_trans h_le_hyp_12026 h_step_hyp_60942
      _ ≤ Real.exp (3 * u) := he _ _ (by linarith)
      _ ≤ _ := h_lt_hyp_2098

theorem convex_measure_le_lem_3670 : IsConvexMeasureExistsPred80 := by
  intro C'
  refine ⟨max 16000 ⌈C'⌉₊, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc q₁ artinGaloisDef_686 q₂ _ _ _ hN hR h_le_hyp_6364 h_step_hyp_51120 h_step_hyp_49738 h_log_le_hyp_928 h_log_le_hyp_906
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := hR.env.log_le_lem_1572
  have h_log_le_hyp_210 : (100 : ℝ) ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T :=
      Real.log_le_log (by positivity) hR.env.polynomial_rings_exists_lem_300.1
    have h2 : Real.log ((10 : ℝ) ^ 5000) = 5000 * Real.log 10 := by
      rw [Real.log_pow]; norm_num
    have h3 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := le_trans h_log_le_hyp_210 h_log_height_hyp_12
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  set u : ℝ := sc.T ^ (1 / 4000 : ℝ) with h_step_hyp_27284
  have h_le_hyp_7448 : Θ ^ 4 ≤ u := by
    have hc : 16000 ≤ max 16000 ⌈C'⌉₊ := le_max_left _ _
    have h2 : Θ ^ (16000 : ℕ) ≤ sc.T :=
      le_trans (pow_le_pow_right₀ (by linarith) hc) hR.env.prop_fld_1010
    have h3 : (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) = Θ ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660]; norm_num
    calc Θ ^ 4 = (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) := h3.symm
      _ ≤ u := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have h_le_hyp_2356 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_14926 : 100 * Θ ≤ Θ ^ 2 := by nlinarith [mul_nonneg h_le_hyp_6660 (sub_nonneg.mpr h_le_hyp_4388)]
  have h_le_hyp_13306 : (100 : ℝ) ≤ u := by nlinarith
  have hu2 : u ^ 2 = sc.T ^ (1 / 2000 : ℝ) := by
    rw [h_step_hyp_27284, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_lt_hyp_562 : u ^ 4 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_hyp_27284, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have hh : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) hR.env.polynomial_rings_le_lem_1844
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < h := by linarith
  have hC : C' * Real.log sc.T ≤ u := by
    have h_eq_zero_hyp_128 : C' ≤ ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil C') (by exact_mod_cast le_max_right _ _)
    have diff_on_diff_exists_lem_8 : ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hR.env.polynomial_rings_le_lem_1844
    have h_le_hyp_4022 : 0 ≤ Real.log sc.T := by linarith
    nlinarith [hR.log_le_lem_208]
  have hY : sc.Y ^ sc.n ≤ Real.exp Θ := by
    rcases eq_or_ne sc.Y 0 with h0 | h0
    · rw [h0, zero_pow (by have := sc.core_arithmetic_le_lem_838; omega)]; exact (Real.exp_pos _).le
    · calc sc.Y ^ sc.n ≤ |sc.Y| ^ sc.n := by rw [← abs_pow]; exact le_abs_self _
        _ = Real.exp (sc.n * Real.log sc.Y) := by
          rw [Real.exp_nat_mul, ← Real.log_abs, Real.exp_log (abs_pos.mpr h0)]
        _ ≤ Real.exp Θ := Real.exp_le_exp.mpr hR.env.log_le_fld_74
  have hU : z + 20 * Real.log sc.T + u ^ 2 ≤ U := by rw [hu2]; exact hR.combinatorics_graph_le_lem_2790
  have h_le_hyp_6522 : h_step_hyp_43606 ≤ u := le_trans hR.prop_fld_1886 (by linarith)
  obtain ⟨Q₂, Q, MatrixLinearNs900, hQ₂, hQ, h_le_hyp_8790, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100, h_step_hyp_13094, h12, h13, h_step_hyp_27294, h_norm_lt_hyp_10⟩ :=
    core_arithmetic_lt_of_log_lem (Y := sc.Y) (n := sc.n) (τ := sc.τ) (C' := C') val_fld_5822 (by linarith) (by nlinarith) h_log_height_hyp_12 hR.val_fld_5334 hR.core_arithmetic_le_lem_4808 h_le_hyp_6522
      (le_trans hR.log_le_lem_208 (by rw [h_step_hyp_27284])) infPlaceFinPlaceDiscrDef hR.env.prop_fld_1580 hY hC hU hR.log_le_fld_10 h_lt_hyp_562
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)) h_le_hyp_6364 h_step_hyp_51120 h_log_le_hyp_928 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)) h_log_le_hyp_906
  refine ⟨Q₂, Q, MatrixLinearNs900, hQ₂, hQ, h_le_hyp_8790, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100, h_step_hyp_13094, h12, h13, h_step_hyp_27294, h_norm_lt_hyp_10, ?_⟩
  intro _
  exact ⟨fun x => Classical.choice ((hR.abelian_heights_eq_lem_2442 (convexMeasureDef_690 (β := β) h η k₀ x)
    (convex_measure_prop_lem_292 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 MatrixLinearNs900 core_arithmetic_eq_lem_23628 h_dvd_hyp_98)⟩

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1072
