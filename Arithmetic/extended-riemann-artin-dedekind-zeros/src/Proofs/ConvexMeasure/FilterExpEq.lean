module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs1862ConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

def IsExpEqPred (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)) (g.β * Real.exp (((i₀ + val_fld_1420 : ℕ) : ℝ) * g.η))

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} in
def convexMeasureDef_418 {sc' : CoreArithmeticNs3364} {κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)] {a : ℕ → ℝ → ℝ≥0}
    (ϖ : ℝ≥0) (R' : ℕ) (K : ∀ i, w.ConvexMeasureNs1206 sc' (Q' i) a) : ConvexMeasureNs1988 w (MatrixLinearNs796 (κ := κ) Q') :=
  PolynomialRingsNs52.card_prop_lem_8 (5 * m) (convexMeasureDef_876 ϖ R' fun v => convexMeasureDef_134 (κ := κ) K v)

private theorem convex_measure_le_lem_1606 {ω : ConvexMeasureNs10} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.CoreArithmeticNs198 Y ζ) (hζ : ζ ≤ ζ') : ω.CoreArithmeticNs198 Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

private theorem convex_measure_prop_lem_1118 {c k j : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {T : ℝ} (hW : ArtinGaloisNs1314 c sc g T) (val_fld_5822 : 1 ≤ T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : ArtinGaloisNs1314 j sc g (T ^ k) := by
  obtain ⟨hK, h_le_hyp_7728, h_step_hyp_55652, hlo, hΛ, h_step_hyp_11400, h_step_hyp_14172, h_mem_hyp_2592⟩ := hW
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_le_hyp_5008 : 1 ≤ g.β * T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_step_hyp_26376 : T ≤ T ^ k := le_self_pow₀ val_fld_5822 (by omega)
  have deriv_coeff_nat_deg_le_lem_6 : (T ^ k) ^ j ≤ T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ val_fld_5822 hkj
  have hb : (g.β * T ^ k) ^ j ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ^ k ≤ (g.β * T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 (by omega)) (by positivity)
    calc (g.β * T ^ k) ^ j ≤ ((g.β * T) ^ k) ^ j := pow_le_pow_left₀ (by positivity) h1 j
      _ = (g.β * T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ (g.β * T) ^ c := pow_le_pow_right₀ h_le_hyp_5008 hkj
  refine ⟨hK.trans h_step_hyp_26376, h_le_hyp_7728.trans h_step_hyp_26376, deriv_coeff_nat_deg_le_lem_6.trans h_step_hyp_55652, hb.trans hlo, hb.trans hΛ, h_step_hyp_11400,
    convex_measure_le_lem_1606 h_step_hyp_14172 (inv_anti₀ (by positivity) deriv_coeff_nat_deg_le_lem_6), h_mem_hyp_2592⟩

private theorem log_le_lem_64 {n m : ℕ} {Y X : ℝ} (hm : m ≤ n) (hX : 0 ≤ X) (h : n * Real.log Y ≤ X) :
    m * Real.log Y ≤ X := by
  rcases le_or_gt 0 (Real.log Y) with hY | hY
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY).trans h
  · have h0 : (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
    linarith

private def matrix_linear_exists_lem_612 (sc : CoreArithmeticNs3364) (m k : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k)
    (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4) (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : CoreArithmeticNs3364 :=
  { sc with
    n := m
    core_arithmetic_le_lem_838 := h1
    log_le_fld_60 := log_le_lem_64 hm (by linarith [sc.artin_galois_le_lem_1846]) sc.log_le_fld_60
    e := (sc.T ^ k)⁻¹
    polynomial_rings_lt_lem_40 := inv_pos.2 (pow_pos (by linarith [sc.artin_galois_le_lem_1846]) k)
    tot_deg_le_lem_36 := by
      rw [one_div]
      exact inv_anti₀ (by linarith [sc.artin_galois_le_lem_1846]) (le_self_pow₀ (by linarith [sc.artin_galois_le_lem_1846]) (by omega))
    prop_fld_2020 := hτ
    prop_fld_1558 := hΛ }

private theorem convex_measure_prop_lem_1356 {c j k m : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h : ConvexMeasureNs1330 c sc g) (hj : j ≤ c) (hjk : j ≤ k)
    (h_le_hyp_4478 : 20 ≤ k) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k) (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4)
    (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : ConvexMeasureNs1330 j (matrix_linear_exists_lem_612 sc m k h1 hm hk hτ hΛ) g := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨h_ne_zero_hyp_2010, h_le_hyp_15186, -⟩ := h.polynomial_rings_exists_lem_300
  obtain ⟨⟨⟨-, h_mem_hyp_2884⟩, hW⟩, h_eq_hyp_6070, h_step_hyp_58986, -⟩ := h
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hW.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
  have he : (sc.T ^ k)⁻¹ ≤ (sc.T ^ j)⁻¹ := inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 hjk)
  have h_log_le_hyp_506 : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := log_le_lem_64 hm (Real.rpow_nonneg val_fld_2864.le _) h_le_hyp_15186
  have h_le_hyp_14096 : (sc.T ^ k)⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg val_fld_2864.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 h_le_hyp_4478)
  exact ⟨⟨⟨he, h_mem_hyp_2884⟩, ArtinGaloisNs1314.convex_measure_prop_lem_1146 hW val_fld_5822 hj⟩, (pow_le_pow_right₀ h_mem_hyp_3552 hj).trans h_eq_hyp_6070,
    (pow_le_pow_right₀ val_fld_2938 hj).trans h_step_hyp_58986, ⟨h_ne_zero_hyp_2010, h_log_le_hyp_506, h_le_hyp_14096⟩⟩

private theorem exp_mono_eq_lem (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 : ℕ) : ConvexMeasureNs1862.IsExpEqPred g i₀ kl val_fld_1420 = IsExpEqPred g i₀ kl val_fld_1420 := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.val_fld_6058.le)) g.val_fld_5168.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + val_fld_1420)
  unfold ConvexMeasureNs1862.IsExpEqPred IsExpEqPred
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, CoreArithmeticNs2422.absDef_114, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

theorem log_exists_lem_46 (hH : IsExpGaloisExistsPred) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
    ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    (∀ (α : MatrixLinearNs1586 κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.ConvexMeasureNs1206 sc Q₀ (IsSumZmodLePred g i₀ kl val_fld_1420 α))) →
    ∀ IsMatrixLinearNePred4 : ℝ, Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∃ (R' : ℕ) (sc' : CoreArithmeticNs3364) (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 ∧
      ConvexMeasureNs1330 c' sc' g ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.n = m ∧
      ConvexMeasureNs1216 ((g.β * sc.T) ^ c') Q' ∧ (∀ i, IsMatrixLinearNePred4 * (g.β * sc.T) ^ c' ≤ Q' i) ∧
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧ (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      Nonempty (∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q' α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α)) ∧
      Nonempty (∀ i, w.ConvexMeasureNs1206 sc' (Q' i)
        (Cone.IsPrimeZmodLtPred4 sc'.n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0)))) ∧
      ∃ B : towerBound → MatrixLinearNs796 (κ := κ) Q', MatrixLinearNs1134 B := by
  obtain ⟨IsPolyIdealAbsExistsPred, linearRecurrenceDef_38, matrix_eq_zero_lem_168⟩ := ConvexMeasureNs1862.convex_measure_exists_of_log_lem hH c'
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 3000 * (linearRecurrenceDef_38 + c' + 21) * (linearRecurrenceDef_38 + 1) := ⟨_, rfl⟩
  have hD : 3000 * (linearRecurrenceDef_38 + c' + 21) ≤ c := by
    rw [hc]
    exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  have h_cont_hyp_248 : (linearRecurrenceDef_38 + c' + 20) * linearRecurrenceDef_38 ≤ c := by
    have hA : (linearRecurrenceDef_38 + c' + 21) * (linearRecurrenceDef_38 + 1) ≤ c := by
      rw [hc, mul_assoc]
      exact le_mul_of_one_le_left (Nat.zero_le _) (by norm_num)
    exact (Nat.mul_le_mul (by omega) (by omega)).trans hA
  clear hc
  have h_ne_zero_hyp_1030 : (linearRecurrenceDef_38 + c' + 20 + 1) * 20 ≤ c := by linarith
  refine ⟨IsPolyIdealAbsExistsPred + 1, c, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS h_le_hyp_1992 IsMatrixLinearNePred4 h_abs_hyp_42
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hW := hE.exp_eventually_lem_18.2
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hW.2.2.1
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
  have h_ne_zero_hyp_1506 : (0 : ℝ) < sc.G := by linarith
  have hm1 : 1 ≤ m := hS.prop_fld_1336
  have hmn : m ≤ sc.n := hS.prop_fld_800.trans hS.r_le_n
  have schemes_curves_mem_lem_272 : 1 ≤ linearRecurrenceDef_38 + c' + 20 := by omega
  have h_mem_hyp_2734 : sc.T ^ (linearRecurrenceDef_38 + c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  have artin_galois_eq_lem_7246 : sc.e ≤ (sc.T ^ (linearRecurrenceDef_38 + c' + 20))⁻¹ := hE.exp_eventually_lem_18.1.1.trans (inv_anti₀ (pow_pos val_fld_2864 _) h_mem_hyp_2734)
  have hτ' : sc.τ ≤ ((sc.T ^ (linearRecurrenceDef_38 + c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.prop_fld_2020.trans (pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le)
      (div_le_div_of_nonneg_right artin_galois_eq_lem_7246 val_fld_2864.le) 4)
  have h_eq_hyp_8132 : (sc.G / (sc.T ^ (linearRecurrenceDef_38 + c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have h1 : sc.G * sc.T ^ (linearRecurrenceDef_38 + c' + 20) ≤ sc.G ^ (linearRecurrenceDef_38 + c' + 20 + 1) := by
      rw [show sc.G ^ (linearRecurrenceDef_38 + c' + 20 + 1) = sc.G * sc.G ^ (linearRecurrenceDef_38 + c' + 20) from pow_succ' _ _]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ val_fld_2864.le sc.polynomial_rings_le_lem_1844 _) h_ne_zero_hyp_1506.le
    calc (sc.G / (sc.T ^ (linearRecurrenceDef_38 + c' + 20))⁻¹) ^ 20 = (sc.G * sc.T ^ (linearRecurrenceDef_38 + c' + 20)) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G ^ (linearRecurrenceDef_38 + c' + 20 + 1)) ^ 20 := pow_le_pow_left₀ (by positivity) h1 20
      _ = sc.G ^ ((linearRecurrenceDef_38 + c' + 20 + 1) * 20) := (pow_mul _ _ _).symm
      _ ≤ sc.G ^ c := pow_le_pow_right₀ val_fld_2938 h_ne_zero_hyp_1030
      _ ≤ sc.ω.Λ := hE.prop_fld_1558
  have h_le_hyp_12090 : ConvexMeasureNs1330 linearRecurrenceDef_38 (matrix_linear_exists_lem_612 sc m (linearRecurrenceDef_38 + c' + 20) hm1 hmn schemes_curves_mem_lem_272 hτ' h_eq_hyp_8132) g :=
    convex_measure_prop_lem_1356 hE (by omega) (by omega) (by omega) hm1 hmn schemes_curves_mem_lem_272 hτ' h_eq_hyp_8132
  have h_closed_hyp_24 : ConvexMeasureNs1330 c' (matrix_linear_exists_lem_612 sc m (linearRecurrenceDef_38 + c' + 20) hm1 hmn schemes_curves_mem_lem_272 hτ' h_eq_hyp_8132) g :=
    convex_measure_prop_lem_1356 hE (by omega) (by omega) (by omega) hm1 hmn schemes_curves_mem_lem_272 hτ' h_eq_hyp_8132
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [hS.core_arithmetic_le_lem_686]
  have hε0 := hS.ε_pos
  have h_lt_hyp_398 : (1 : ℝ) ≤ ((IsPolyIdealAbsExistsPred + 1 : ℕ) : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    push_cast
    linarith [(Nat.cast_nonneg IsPolyIdealAbsExistsPred : (0 : ℝ) ≤ IsPolyIdealAbsExistsPred), hS.card_le_lem_534]
  have hS' : ConvexMeasureNs2232 IsPolyIdealAbsExistsPred linearRecurrenceDef_38 (matrix_linear_exists_lem_612 sc m (linearRecurrenceDef_38 + c' + 20) hm1 hmn schemes_curves_mem_lem_272 hτ' h_eq_hyp_8132) g ε Θ m κ m N ϖ i₀ kl val_fld_1420 := by
    refine ⟨hS.ε_pos, hS.card_le_lem_534, hS.prop_fld_1322, hS.prop_fld_498, le_rfl, hm1, le_rfl, ?_, hS.val_fld_5624, hS.prop_fld_1544, hS.log_le_fld_64,
      hS.core_arithmetic_le_lem_686, ?_, ?_, hS.submodule_le_lem_178, hS.prop_fld_540, hS.val_fld_4342, hS.log_eq_fld_2, hS.core_arithmetic_ne_lem_212, ?_, hS.log_le_fld_50⟩
    · exact (Nat.cast_le.mpr hS.prop_fld_800).trans hS.r_le
    · have h := hS.core_arithmetic_le_lem_4586
      push_cast at h
      linarith
    · exact (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans hS.prop_fld_538
    · refine le_trans ?_ hS.convex_measure_le_lem_1188
      have val_fld_5594 : 0 ≤ (IsPolyIdealAbsExistsPred : ℝ) / ε := div_nonneg (Nat.cast_nonneg _) hε0.le
      have h_step_hyp_31332 : (IsPolyIdealAbsExistsPred : ℝ) / ε ≤ ((IsPolyIdealAbsExistsPred + 1 : ℕ) : ℝ) / ε :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hε0.le
      have h1 : ((IsPolyIdealAbsExistsPred : ℝ) / ε) ^ m ≤ (((IsPolyIdealAbsExistsPred + 1 : ℕ) : ℝ) / ε) ^ r :=
        (pow_le_pow_left₀ val_fld_5594 h_step_hyp_31332 m).trans (pow_le_pow_right₀ h_lt_hyp_398 hS.prop_fld_800)
      exact mul_le_mul h1 (pow_le_pow_right₀ val_fld_5822 (by omega)) (by positivity) (by positivity)
  have h_le_hyp_2042 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
    have hl : (c : ℝ) * Real.log Θ ≤ Real.log sc.T := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos h_le_hyp_6660 _) hS.prop_fld_538
    have h_log_le_hyp_806 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_hyp_10286
    have hc3 : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by linarith)
    have prop_fld_212 := mul_le_mul_of_nonneg_right hc3 h_log_le_hyp_806
    rw [Real.rpow_def_of_pos val_fld_2864, ← Real.exp_log (pow_pos h_le_hyp_6660 3), Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have h_log_le_hyp_106 : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 := by
    have h4 : 4 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ, hS.core_arithmetic_le_lem_686]
    rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
    · have h_le_hyp_6188 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.prop_fld_800).trans hS.r_le
      have h2 : (m : ℝ) * Real.log sc.Y ≤ Θ ^ 2 := by
        rw [sq]
        exact mul_le_mul h_le_hyp_6188 hS.log_le_fld_64 hY (by linarith)
      linarith
    · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
      have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
      linarith
  have h_mem_hyp_1310 : ArtinGaloisNs1314 linearRecurrenceDef_38 sc g (sc.T ^ (linearRecurrenceDef_38 + c' + 20)) := convex_measure_prop_lem_1118 hW val_fld_5822 schemes_curves_mem_lem_272 h_cont_hyp_248
  have hb : (g.β * sc.T ^ (linearRecurrenceDef_38 + c' + 20)) ^ linearRecurrenceDef_38 ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (linearRecurrenceDef_38 + c' + 20) ≤ (g.β * sc.T) ^ (linearRecurrenceDef_38 + c' + 20) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 (by omega)) (by positivity)
    calc (g.β * sc.T ^ (linearRecurrenceDef_38 + c' + 20)) ^ linearRecurrenceDef_38 ≤ ((g.β * sc.T) ^ (linearRecurrenceDef_38 + c' + 20)) ^ linearRecurrenceDef_38 :=
          pow_le_pow_left₀ (by positivity) h1 linearRecurrenceDef_38
      _ = (g.β * sc.T) ^ ((linearRecurrenceDef_38 + c' + 20) * linearRecurrenceDef_38) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_le_hyp_5008 h_cont_hyp_248
  have h_eq_hyp_2388 : sc.τ ≤ ((sc.T ^ (linearRecurrenceDef_38 + c' + 20)) ^ linearRecurrenceDef_38)⁻¹ := by
    have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [one_div]; exact inv_le_one_of_one_le₀ val_fld_5822)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.polynomial_rings_lt_lem_40.le val_fld_5822
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) (h1.trans he1) (by norm_num)
    have h3 : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (linearRecurrenceDef_38 + c' + 20)) ^ linearRecurrenceDef_38)⁻¹ := by
      rw [← pow_mul]
      exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 h_cont_hyp_248)
    exact sc.prop_fld_2020.trans (h2.trans (h1.trans (hE.exp_eventually_lem_18.1.1.trans h3)))
  obtain ⟨Q', h_ne_zero_hyp_604, hQR, h_step_hyp_20778, h_log_le_hyp_132, h_step_hyp_27444, ⟨IsAnalyticDetDerivLePred⟩, R', hR1, h_le_hyp_668⟩ :=
    matrix_eq_zero_lem_168 w (matrix_linear_exists_lem_612 sc m (linearRecurrenceDef_38 + c' + 20) hm1 hmn schemes_curves_mem_lem_272 hτ' h_eq_hyp_8132) g h_le_hyp_12090 ε Θ m κ m N ϖ i₀ kl val_fld_1420 hS' h_log_le_hyp_106
      (by show ArtinGaloisNs1314 linearRecurrenceDef_38 sc g ((sc.T ^ (linearRecurrenceDef_38 + c' + 20))⁻¹)⁻¹; rw [inv_inv]; exact h_mem_hyp_1310)
      (by show (g.β * ((sc.T ^ (linearRecurrenceDef_38 + c' + 20))⁻¹)⁻¹) ^ linearRecurrenceDef_38 ≤ sc.G; rw [inv_inv]; exact hb.trans hE.matrix_linear_mem_of_mvpoly_poly_lem_134)
      (by show sc.τ ≤ ((((sc.T ^ (linearRecurrenceDef_38 + c' + 20))⁻¹)⁻¹) ^ linearRecurrenceDef_38)⁻¹; rw [inv_inv]; exact h_eq_hyp_2388)
      IsMatrixLinearNePred4 h_abs_hyp_42
  have h_log_hyp_216 : ∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (h_log_le_hyp_132 i).trans (half_le_self (Real.rpow_nonneg val_fld_2864.le _))
  obtain ⟨B, -, -, hB, -⟩ := disjoint_exists_lem_62 (MatrixLinearNs796 (κ := κ) Q') ∅
  refine ⟨R', matrix_linear_exists_lem_612 sc m (linearRecurrenceDef_38 + c' + 20) hm1 hmn schemes_curves_mem_lem_272 hτ' h_eq_hyp_8132, Q', h_ne_zero_hyp_604, hR1, h_le_hyp_668, h_closed_hyp_24, rfl, rfl, rfl, rfl, h_step_hyp_27444, ?_,
    h_step_hyp_20778, h_log_le_hyp_132, ?_, ?_, B, hB⟩
  · intro i
    have h_le_hyp_4640 : (0 : ℝ) ≤ (g.β * sc.T) ^ c' := pow_nonneg (by positivity) c'
    calc IsMatrixLinearNePred4 * (g.β * sc.T) ^ c' ≤ max 1 IsMatrixLinearNePred4 * (g.β * sc.T) ^ c' :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) h_le_hyp_4640
      _ ≤ Q' i := hQR i
  · exact ⟨fun α => (h_le_hyp_1992 α (Q' α.2) (h_step_hyp_20778 _) (h_log_hyp_216 _)).some⟩
  · rw [← exp_mono_eq_lem g i₀ kl val_fld_1420]
    exact ⟨IsAnalyticDetDerivLePred⟩

end ArtinDedekindLSeries.Filter
