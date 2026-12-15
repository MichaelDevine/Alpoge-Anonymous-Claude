module

public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmetic1774
public import Proofs.CombinatoricsGraph.CoreArithmeticNs872CombinatoricsGraphEq
public import Proofs.ConvexMeasure.CutOutInWeightSqrtExistsPred2
public import Proofs.CoreArithmetic.CoreArithmeticNs3496CoreArithmeticLePart2
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart8

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem sqrt_le_lem_78 {G M n δ δ₁ ce η e₀ L CoreArithmeticNs1070 : ℝ} (h_ne_zero_hyp_1506 : 0 ≤ G) (h_finrank_le_hyp_18 : G ≤ M * n) (hM : 1 ≤ M) (hn : 1 ≤ n)
    (h_le_hyp_4398 : CoreArithmeticNs1070 = Real.sqrt n) (hδ : 0 ≤ δ) (h_le_hyp_2888 : 0 ≤ δ₁) (hδ₁ : δ₁ ≤ 1) (h_ne_zero_hyp_552 : 0 ≤ ce) (hce : ce ≤ η)
    (hη : η ≤ 1) (he0 : 0 ≤ e₀) (hL : 0 ≤ L) (hb : e₀ + L ≤ η) :
    ((Real.sqrt G + ((δ₁ + ce) * Real.sqrt M + e₀ + L)) ^ 2 - G + 20 * (δ + ce) * M * CoreArithmeticNs1070) / M ≤
      30 * n * (δ + δ₁ + η) := by
  subst h_le_hyp_4398
  have hr : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
  have hp : 1 ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hM' : M = Real.sqrt M ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hn' : n = Real.sqrt n ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hG' : G = Real.sqrt G ^ 2 := (Real.sq_sqrt h_ne_zero_hyp_1506).symm
  have hg0 : 0 ≤ Real.sqrt G := Real.sqrt_nonneg _
  have hg : Real.sqrt G ≤ Real.sqrt M * Real.sqrt n := by
    rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt h_finrank_le_hyp_18
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < M)]
  generalize Real.sqrt G = g at hg0 hg hG' ⊢
  generalize Real.sqrt M = r at hr hM' hg ⊢
  generalize Real.sqrt n = p at hp hn' hg ⊢
  subst hM' hn' hG'
  have hu0 : 0 ≤ δ₁ + ce := by linarith
  have hu2 : δ₁ + ce ≤ 2 := by linarith
  have polynomial_rings_eq_lem_496 : 0 ≤ e₀ + L := by linarith
  have h_step_hyp_9322 : 1 ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul hr hp zero_le_one (by linarith : (0 : ℝ) ≤ r)]
  have hpp : p ≤ p ^ 2 := by nlinarith
  have h_eq_hyp_2206 : r ≤ r ^ 2 := by nlinarith
  have norm_le_lem_480 : r ^ 2 ≤ r ^ 2 * p ^ 2 := by nlinarith
  have hrp : r * p ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul h_eq_hyp_2206 hpp (by linarith) (by nlinarith)]
  have h_lt_hyp_1594 : r ^ 2 * p ≤ r ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_left hpp (by positivity)
  have h1 : g * ((δ₁ + ce) * r + e₀ + L) ≤ r * p * ((δ₁ + ce) * r + e₀ + L) :=
    mul_le_mul_of_nonneg_right hg (by positivity)
  have h2 : ((δ₁ + ce) * r + e₀ + L) ^ 2 ≤ 2 * ((δ₁ + ce) * r) ^ 2 + 2 * (e₀ + L) ^ 2 := by
    nlinarith [sq_nonneg ((δ₁ + ce) * r - (e₀ + L))]
  have h4 : ((δ₁ + ce) * r) ^ 2 ≤ 2 * (δ₁ + ce) * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ (δ₁ + ce) * r ^ 2)
    nlinarith
  have h5 : (e₀ + L) ^ 2 ≤ e₀ + L := by nlinarith
  have linear_recurrence_eq_lem_486 : (δ₁ + ce) * (r ^ 2 * p) ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left h_lt_hyp_1594 hu0
  have linear_recurrence_eq_lem_500 : (e₀ + L) * (r * p) ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hrp polynomial_rings_eq_lem_496
  have linear_recurrence_eq_lem_320 : (δ₁ + ce) * r ^ 2 ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left norm_le_lem_480 hu0
  have linear_recurrence_eq_lem_844 : (e₀ + L) * 1 ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left h_step_hyp_9322 polynomial_rings_eq_lem_496
  have linear_recurrence_eq_lem_372 : (δ + ce) * (r ^ 2 * p) ≤ (δ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left h_lt_hyp_1594 (by linarith)
  have core_arithmetic_le_of_matrix_zmod_lem : (r ^ 2 * p ^ 2) * (6 * (δ₁ + ce) + 4 * (e₀ + L) + 20 * δ + 20 * ce) ≤
      (r ^ 2 * p ^ 2) * (30 * (δ + δ₁ + η)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [h1, h2, h4, h5, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem]

set_option maxHeartbeats 800000 in
theorem log_card_le_lem_58 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → AbelianHeightsNs136} {m e e₃ e'' : ℕ} {U R D o δ δ₁ Λ e₀ : ℝ} (v : ConvexMeasureNs1988 w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ h_step_hyp_47426 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → (∀ α, (P α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) →
    WittSubspaceNs42 v R D o → ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) v (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, ZmodLogZmodStruct w sc (2 ^ e₃) (convexMeasureDef_770 h η P α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le IsZmodZmodEqPred20 v (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (δ₁ * Real.sqrt (Fintype.card σ))) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → TensorLiouvilleNs16 v (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ →
    e₃ + sc.n ≤ e → e'' + sc.n ≤ e₃ → 5 * sc.n ≤ e'' →
    Nonempty (AbelianHeightsNs16 w sc h η P (fun _ : σ => 2 ^ e'') (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ)))
      (Real.sqrt (30 * sc.n * (δ + δ₁ + η)))) := by
  obtain ⟨h_step_hyp_53090, C₁, hsup⟩ := log_le_lem_1588 hH
  obtain ⟨h_step_hyp_60790, C₂, -, -, h_step_hyp_9926⟩ := card_le_lem_824 hH
  obtain ⟨IsSumEqPred54, IsTensorLiouvillePropPred10⟩ := CutOutInWeight.log_zmod_le_lem_12
  obtain ⟨h_step_hyp_46334, h_step_hyp_52744⟩ := core_arithmetic_le_lem_4942 (max IsSumEqPred54 8)
  refine ⟨max h_step_hyp_53090 (max h_step_hyp_60790 h_step_hyp_46334), max (max IsSumEqPred54 8) (max C₁ C₂), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hs1⟩ := hsup ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, det_eq_lem_132⟩ := h_step_hyp_9926 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_le_hyp_13608⟩ := h_step_hyp_52744 ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 10), ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η σ _ _ _ P m e e₃ e'' U R D o δ δ₁ Λ e₀ v hx hS val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_14068 h_step_hyp_12692 hD0 h_eq_hyp_6942 h_le_hyp_1724 h_le_hyp_14604
    hmn h_log_le_hyp_774 prop_fld_1244 hδ1 h_le_hyp_2888 h_step_hyp_23894 hP log_height_finrank_le_lem_62 h_step_hyp_46372 mvpoly_poly_ideal_exists_lem_42 h_le_hyp_6862 h_step_hyp_10550 h_le_hyp_13278 h_le_hyp_6262 absDef_164 h_eq_hyp_1590 he'' h_le_hyp_10390
  have hS1 : MatrixLinearNs1402 ce c₁ C₁ B x h_step_hyp_47426 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have hS2 : MatrixLinearNs1402 ce c₂ C₂ B x h_step_hyp_47426 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have val_fld_3972 : MatrixLinearNs1402 ce c₃ (max IsSumEqPred54 8) B x h_step_hyp_47426 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (le_max_left _ _) le_rfl
  obtain ⟨h_step_hyp_56632, h_le_hyp_1006, h_step_hyp_26376, h_le_hyp_5510, h_le_hyp_11400, -, h_card_lt_hyp, h_sum_hyp_8, prop_fld_1586, h_eq_hyp_1070⟩ := h_le_hyp_13608 hx val_fld_3972
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have h_le_hyp_1522 : h_step_hyp_47426 ≤ Θ := hS.prop_fld_430
  have h_lt_hyp_1032 : 0 < η := hS.val_fld_6058
  have h_le_hyp_6070 : η ≤ 1 / 10000 := hS.step.convex_measure_le_lem_2342
  have h_le_hyp_4440 : Θ⁻¹ ≤ η := (inv_le_comm₀ h_lt_hyp_1032 h_le_hyp_6660).mp hS.step.eta
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_step_hyp_45820 : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have h_log_hyp_176 : Real.log (h * sc.T) ≤ Θ := hS.step.hT
  have h_log_height_hyp_12 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log val_fld_2864 h_step_hyp_26376
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_le_hyp_7092 : (10 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ) := by
    exact_mod_cast (by simp : 10 ≤ max (max c₁ c₂) (max c₃ 10))
  have h_log_le_hyp_858 : 10 * Real.log sc.T ≤ sc.n := by
    linarith [hS.log_le_fld_56, mul_le_mul_of_nonneg_right h_le_hyp_7092 h_log_le_hyp_614,
      mul_le_mul_of_nonneg_left h_log_height_hyp_12 (by positivity : (0 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ))]
  have h_log_hyp_74 : 1 ≤ Real.log sc.Y := by
    have hY : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) hY
  have h_le_hyp_1174 : (sc.n : ℝ) ≤ Θ := by
    linarith [hS.step.coreArithmeticDef_1150, mul_le_mul_of_nonneg_left h_log_hyp_74 (by positivity : (0 : ℝ) ≤ sc.n)]
  have h_log_le_hyp_1058 : Real.log sc.T ≤ Θ := by linarith
  set t : ℝ := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have matrix_linear_exists_lem_1318 : 0 < t := Real.rpow_pos_of_pos val_fld_2864 _
  have hrp : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 10 ^ 5) = t ^ k := by
    intro k; rw [ht, ← Real.rpow_natCast (sc.T ^ (1 / 10 ^ 5 : ℝ)) k, ← Real.rpow_mul val_fld_2864.le]; congr 1; ring
  have h_le_hyp_14390 : Θ ≤ t :=
    (le_self_pow₀ (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_right IsSumEqPred54 8)).ne').trans prop_fld_1586
  have h_le_hyp_4366 : 100 ≤ t := by linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b := fun a b hab => pow_le_pow_right₀ core_arithmetic_eq_lem_1284 hab
  have hA : sc.T ^ (1 / 1000 : ℝ) = t ^ 100 := by rw [← hrp]; norm_num
  have h_le_hyp_1738 : sc.T ^ (1 / 2 : ℝ) = t ^ 50000 := by rw [← hrp]; norm_num
  have h_tendsto_hyp_58 : sc.T = t ^ 100000 := by rw [← hrp]; norm_num
  have polynomial_rings_eq_lem_2624 : 100 * t ≤ t ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_le_hyp_4366 matrix_linear_exists_lem_1318.le
  have polynomial_rings_le_lem_24 : 10000 * t ≤ t ^ 3 := by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_2624 matrix_linear_exists_lem_1318.le, mul_le_mul_of_nonneg_left h_le_hyp_4366 matrix_linear_exists_lem_1318.le]
  have h_eq_hyp_5946 : 100 * t ^ 100 ≤ t ^ 101 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left h_le_hyp_4366 (pow_nonneg matrix_linear_exists_lem_1318.le 100)]
  have h_eq_hyp_2320 := hmono 101 100000 (by norm_num)
  have h_le_hyp_9150 := hmono 2 100 (by norm_num)
  have h_step_hyp_38394 := hmono 3 100 (by norm_num)
  have h_le_hyp_12538 : t ≤ t ^ 100 := by simpa using hmono 1 100 (by norm_num)
  have htT : t ^ 100 ≤ sc.T := by rw [h_tendsto_hyp_58]; exact hmono 100 100000 (by norm_num)
  have h_le_hyp_11298 : Θ ≤ sc.T := by linarith
  rw [hA] at val_fld_4958 polynomial_rings_le_lem_644
  have h_le_hyp_2174 : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith [mul_le_mul_of_nonneg_left this.le (by positivity : (0 : ℝ) ≤ sc.n)]
  have hpow2 : ∀ a b : ℕ, a + sc.n ≤ b → (2 : ℝ) ^ a * sc.T ^ 4 ≤ (2 : ℝ) ^ b := fun a b hab =>
    calc (2 : ℝ) ^ a * sc.T ^ 4 ≤ 2 ^ a * 2 ^ sc.n := mul_le_mul_of_nonneg_left h_le_hyp_2174 (by positivity)
      _ = 2 ^ (a + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
  have h_step_hyp_39136 : sc.e ≤ (sc.T ^ IsSumEqPred54)⁻¹ :=
    h_le_hyp_1006.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (le_max_left _ _)))
  have hUT : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith
  have h_mem_hyp_3324 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have h_ideal_hyp_58 : ConvexMeasureNs848 w sc h η m 0 (TensorLiouvilleNs168.logDef_38 η) (3 * sc.n * Real.log sc.Y) (U + 30 * Real.log sc.T)
      (5 * sc.n * Real.log 2) := (hs1 (w := w) hx hS1 hmn hUT).1
  have h_step_hyp_59844 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have h_sqrt_le_hyp_36 : 1 ≤ Real.sqrt sc.n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have h_sqrt_le_hyp_108 : Real.sqrt sc.n ≤ sc.n := by
    linarith only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ sc.n),
      mul_le_mul_of_nonneg_left h_sqrt_le_hyp_36 (Real.sqrt_nonneg (sc.n : ℝ))]
  have h_le_hyp_10760 : Real.sqrt sc.n ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have h_lt_hyp_2118 : ∀ α, sumIntegralDef sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P α) ≤ sc.n := fun α =>
    (det_eq_lem_132 (w := w) hx hS2 hmn hP α).trans (by exact_mod_cast hmn)
  have h_step_hyp_50656 : ∀ α, sumIntegralDef sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P α) ≤ Real.sqrt sc.n ^ 2 := fun α => by
    rw [Real.sq_sqrt (by positivity)]; exact h_lt_hyp_2118 α
  have h_mem_hyp_3974 : ∀ α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    push_cast; rw [Real.log_pow]; linarith
  have h_step_hyp_40220 : ∀ α : σ, ((2 ^ e'' : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e₃ : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ he''
  have h_step_hyp_49656 : ∀ α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ h_eq_hyp_1590
  have deriv_card_coeff_prop_lem : ∀ α : σ, 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e'' : ℕ) : ℝ) := fun _ => by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_10390) (Real.log_nonneg (by norm_num))
  have h_log_le_hyp_884 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have artin_galois_exists_lem_838 : 12 * Θ ≤ (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 := by
    have := Nat.le_ceil (12 * Θ / Real.log 2); rwa [div_le_iff₀ h_log_le_hyp_884] at this
  have hku : (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ 12 * Θ + 1 := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 12 * Θ / Real.log 2)) h_log_le_hyp_884
    rw [add_mul, div_mul_cancel₀ _ h_log_le_hyp_884.ne'] at this
    linarith [Real.log_two_lt_d9]
  have h_step_hyp_4534 : ∀ α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) := fun _ => by
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hQ : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ∧
      Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T := fun _ => by
    push_cast; rw [Real.log_pow]
    exact ⟨by linarith [hS.step.coreArithmeticDef_1150], by linarith⟩
  have hnorm : ∀ X, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← matrix_linear_exists_lem_1344 v X hX, h_le_hyp_1738]
    have h1 := ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3496.core_arithmetic_le_lem_4434 h_step_hyp_14068 h_le_hyp_1724 log_height_finrank_le_lem_62
    have h2 : sc.T ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
    have h3 := hmono 2 50000 (by norm_num)
    linarith
  have combinatorics_graph_ne_zero_lem_98 : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) = (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; push_cast; rw [Real.log_pow]
  have h_le_hyp_1988 : 0 ≤ (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by positivity
  have h_log_card_le_hyp_4 : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ :=
    mul_le_mul h_step_hyp_45820 (h_log_le_hyp_774.trans h_le_hyp_1522) (by positivity) h_le_hyp_6660.le
  obtain ⟨s, h_step_hyp_2560⟩ : ∃ s : ℝ, s = Real.sqrt (1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ))) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [h_step_hyp_2560]; exact Real.sqrt_nonneg _
  have det_eq_lem_132 : s ^ 2 = 1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) := by
    rw [h_step_hyp_2560, Real.sq_sqrt (by rw [combinatorics_graph_ne_zero_lem_98]; linarith)]
  have hs1 : 1 ≤ s := by
    rw [h_step_hyp_2560]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [combinatorics_graph_ne_zero_lem_98]; linarith)
  have h_supp_hyp_8 : s ≤ 2 * Θ := by
    have hsq : s ^ 2 ≤ (2 * Θ) ^ 2 := by rw [det_eq_lem_132, combinatorics_graph_ne_zero_lem_98]; linarith [mul_le_mul_of_nonneg_left h_le_hyp_4388 h_le_hyp_6660.le]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hs0, Real.sqrt_sq (by positivity)] at this
  have h_sum_hyp_338 : s ≤ sc.T := by linarith
  have h_log_hyp_190 : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) ≤ s ^ 2 := by rw [det_eq_lem_132]; linarith
  have h_log_hyp_448 : Real.log (s / sc.T⁻¹) ≤ 2 * Real.log sc.T := by
    rw [div_inv_eq_mul]
    calc Real.log (s * sc.T) ≤ Real.log (sc.T * sc.T) :=
          Real.log_le_log (mul_pos (by linarith) val_fld_2864) (mul_le_mul_of_nonneg_right h_sum_hyp_338 val_fld_2864.le)
      _ = 2 * Real.log sc.T := by rw [Real.log_mul val_fld_2864.ne' val_fld_2864.ne']; ring
  have h_log_le_hyp_302 : 0 ≤ Real.log (s / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hs1 val_fld_5822)
  have h_step_hyp_27632 : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ Θ ^ 3 := by
    have h_le_hyp_11598 : s * (1 + Real.log (s / sc.T⁻¹)) ≤ (2 * Θ) * (1 + 2 * Θ) :=
      mul_le_mul h_supp_hyp_8 (by linarith) (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h_le_hyp_4388 (sq_nonneg Θ), mul_le_mul_of_nonneg_left h_le_hyp_4388 h_le_hyp_6660.le]
  have h_le_hyp_11376 : Θ ^ 3 ≤ sc.T := (pow_le_pow_left₀ h_le_hyp_6660.le h_le_hyp_14390 3).trans (h_step_hyp_38394.trans htT)
  have hX : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ sc.T := h_step_hyp_27632.trans h_le_hyp_11376
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) h_eq_hyp_1070
  have h_mem_hyp_3828 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    have h5 : (100 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) h_le_hyp_4366 5
    have core_arithmetic_eq_lem_23628 : 10 ^ 9 * t ≤ t ^ 6 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right h5 matrix_linear_exists_lem_1318.le]
    have h7 := hmono 6 100 (by norm_num)
    have h_le_hyp_7080 : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by rw [sq]; linarith [mul_le_mul_of_nonneg_left val_fld_5822 val_fld_2864.le]
    rw [le_div_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left h_le_hyp_7080 h0.le]
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 val_fld_2864
  have h_step_hyp_98 : sc.T * u = 1 := mul_inv_cancel₀ val_fld_2864.ne'
  have h_le_hyp_13306 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_13692
  have h_mem_hyp_2606 : (Fintype.card σ : ℝ) ≤ sc.T := by linarith
  have h_eq_hyp_732 : (sc.T ^ 4)⁻¹ = u ^ 4 := (inv_pow sc.T 4).symm
  have h_step_hyp_15454 : sc.T * u ^ 4 = u ^ 3 := by rw [show sc.T * u ^ 4 = (sc.T * u) * u ^ 3 by ring, h_step_hyp_98, one_mul]
  have h_step_hyp_11150 : sc.T * u ^ 3 = u ^ 2 := by rw [show sc.T * u ^ 3 = (sc.T * u) * u ^ 2 by ring, h_step_hyp_98, one_mul]
  have h_le_hyp_8702 : 0 < (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ := mul_pos (by linarith) (by positivity)
  have hτ : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ u ^ 3 := by
    rw [h_eq_hyp_732, ← h_step_hyp_15454]; exact mul_le_mul_of_nonneg_right h_mem_hyp_2606 (by positivity)
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by linarith [pow_le_one₀ hu0.le (by linarith : u ≤ 1) (n := 3)]
  have h_le_hyp_12890 : ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ^ (3 / 4 : ℝ) ≤ Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge h_le_hyp_8702 hτ1 (by norm_num)
  have h_sqrt_hyp_14 : Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ≤ u / 6 := by
    have : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ (u / 6) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left h_le_hyp_13306 (sq_nonneg u)]
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq (by positivity)] at this
  have h_le_hyp_13786 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by rw [hA]; linarith
  have h_mem_hyp_1942 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ * sc.T ^ (1 / 1000 : ℝ) ≤ u ^ 2 := by
    calc _ ≤ u ^ 3 * sc.T := mul_le_mul hτ h_le_hyp_13786 (Real.rpow_pos_of_pos val_fld_2864 _).le (pow_nonneg hu0.le 3)
      _ = u ^ 2 := by rw [mul_comm]; exact h_step_hyp_11150
  have h_le_hyp_7448 : 4 * Θ ^ 4 ≤ sc.T := by
    have h4 := pow_le_pow_left₀ h_le_hyp_6660.le h_le_hyp_14390 4
    have h5 := hmono 5 100 (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h_le_hyp_4366 (pow_nonneg matrix_linear_exists_lem_1318.le 4)]
  have hκ : artinGaloisDef_72 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ ^ 2)⁻¹ := by
    unfold artinGaloisDef_72
    rw [show (2 * Θ ^ 2)⁻¹ = Real.sqrt (((2 * Θ ^ 2)⁻¹) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have hsq : ((2 * Θ ^ 2)⁻¹) ^ 2 = (4 * Θ ^ 4)⁻¹ := by rw [inv_pow]; ring
    have h_lt_hyp_562 : u ≤ (4 * Θ ^ 4)⁻¹ := inv_anti₀ (by positivity) h_le_hyp_7448
    rw [hsq]
    linarith [mul_le_mul_of_nonneg_left h_le_hyp_13306 hu0.le]
  have h_le_hyp_4022 : 0 ≤ Λ * artinGaloisDef_72 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) :=
    mul_nonneg h_le_hyp_6862 (by unfold artinGaloisDef_72; exact Real.sqrt_nonneg _)
  have hL : Λ * artinGaloisDef_72 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ)⁻¹ := by
    calc _ ≤ Θ * (2 * Θ ^ 2)⁻¹ :=
          mul_le_mul h_step_hyp_10550 hκ (by unfold artinGaloisDef_72; exact Real.sqrt_nonneg _) h_le_hyp_6660.le
      _ = (2 * Θ)⁻¹ := by field_simp <;> ring
  have h_ne_zero_hyp_1798 : e₀ ≤ (2 * Θ)⁻¹ := by
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) = (t ^ 50000)⁻¹ := by rw [Real.rpow_neg val_fld_2864.le, h_le_hyp_1738]
    have h2 : 2 * Θ ≤ t ^ 50000 := by linarith [hmono 2 50000 (by norm_num)]
    rw [h1] at h_le_hyp_6262
    exact h_le_hyp_6262.trans (inv_anti₀ (by positivity) h2)
  have h_step_hyp_55330 : e₀ + Λ * artinGaloisDef_72 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ η := by
    have : (2 * Θ)⁻¹ + (2 * Θ)⁻¹ = Θ⁻¹ := by field_simp <;> ring
    linarith
  have h_ne_zero_hyp_552 : 0 ≤ ConvexMeasureNs1482.convexMeasureDef_656 sc := by unfold ConvexMeasureNs1482.convexMeasureDef_656 ConvexMeasureNs1482.tendstoDef; positivity
  have hce : ConvexMeasureNs1482.convexMeasureDef_656 sc ≤ η := by
    have h_eq_hyp_7130 : ConvexMeasureNs1482.convexMeasureDef_656 sc ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
      unfold ConvexMeasureNs1482.convexMeasureDef_656 ConvexMeasureNs1482.tendstoDef; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have : ConvexMeasureNs1482.tendstoDef sc 9 ≤ Θ ^ (max IsSumEqPred54 8) * ConvexMeasureNs1482.tendstoDef sc 9 :=
      le_mul_of_one_le_left (by unfold ConvexMeasureNs1482.tendstoDef; positivity) (one_le_pow₀ (by linarith))
    linarith
  have h_ne_zero_hyp_1506 : 0 ≤ ∑ α, sumIntegralDef sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P α) :=
    Finset.sum_nonneg (fun α _ => convex_measure_le_lem_310 _ _ _)
  have h_finrank_le_hyp_18 : ∑ α, sumIntegralDef sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P α) ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc _ ≤ ∑ _α : σ, (sc.n : ℝ) := Finset.sum_le_sum (fun α _ => h_lt_hyp_2118 α)
      _ = _ := by simp
  obtain ⟨st, -, -⟩ := IsTensorLiouvillePropPred10 (q := fun _ : σ => 2 ^ e) (q₂ := fun _ : σ => 2 ^ e₃) (q'' := fun _ : σ => 2 ^ e'')
    (Q := fun _ : σ => 2 ^ ⌈12 * Θ / Real.log 2⌉₊) (S := sc.T ^ (1 / 1000 : ℝ)) (MatrixLinearNs1250 := h * sc.T ^ 2)
    (S₁ := sc.T) (h_step_hyp_30626 := sc.T⁻¹) (CoreArithmeticNs1070 := Real.sqrt sc.n) (s := s) (δ' := δ₁) (Λ := Λ) (e₀ := e₀)
    v h_step_hyp_56632 h_step_hyp_39136 h_ideal_hyp_58 hP h_step_hyp_59844 h_sqrt_le_hyp_36 h_le_hyp_10760 h_step_hyp_50656 h_mem_hyp_3324 h_mem_hyp_3974 h_step_hyp_40220 h_step_hyp_49656 deriv_card_coeff_prop_lem h_step_hyp_4534 hQ log_height_finrank_le_lem_62 h_step_hyp_46372 hnorm mvpoly_poly_ideal_exists_lem_42 absDef_164 h_card_lt_hyp
    hs1 h_sum_hyp_338 h_log_hyp_190 hX h_mem_hyp_3828
  have h_log_hyp_372 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (mul_pos h0 val_fld_2864).ne' val_fld_2864.ne']
    linarith
  have h_eq_hyp_7790 : 4 * sc.T ^ 7 ≤ h := by
    have h1 : sc.T ^ 8 ≤ sc.T ^ (max IsSumEqPred54 8) := pow_le_pow_right₀ val_fld_5822 (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ sc.T) (pow_pos val_fld_2864 7).le]
  have h_step_hyp_59190 : D + 2 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_left h_log_hyp_372 (by positivity : (0 : ℝ) ≤ 2 * sc.T ^ 6)]
  have h_supp_eq_hyp_26 : o + 5 * sc.T⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have h_step_hyp_48100 : (5 : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 10)
      rw [hA] at this; linarith
    have h_eq_hyp_32 : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * sc.T⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add val_fld_2864]; norm_num
    rw [h_eq_hyp_32]
    linarith [mul_le_mul_of_nonneg_right h_step_hyp_48100 (inv_nonneg.2 val_fld_2864.le)]
  have h_sqrt_hyp_12 : Real.sqrt (IsSqrtExistsPred2 sc (∑ α, sumIntegralDef sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P α)) (Fintype.card σ)
      (Real.sqrt sc.n) δ δ₁ e₀ Λ (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card σ) ≤
        Real.sqrt (30 * sc.n * (δ + δ₁ + η)) := by
    apply Real.sqrt_le_sqrt
    unfold IsSqrtExistsPred2
    exact sqrt_le_lem_78 h_ne_zero_hyp_1506 h_finrank_le_hyp_18 hσ1 hn1 rfl prop_fld_1244 h_le_hyp_2888 h_step_hyp_23894 h_ne_zero_hyp_552 hce (by linarith) h_le_hyp_13278 h_le_hyp_4022 h_step_hyp_55330
  obtain ⟨s', -⟩ := AbelianHeightsNs16.mono h_step_hyp_59190 h_step_hyp_27632 h_supp_eq_hyp_26 h_sqrt_hyp_12 st
  exact ⟨s'⟩

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
