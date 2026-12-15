module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs2038MatrixLinearNs104
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038.CoreArithmeticNs3506

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

theorem log_exists_lem_6 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ConvexMeasureNs1482.IsTendstoEqPred20 sc ∧ ∀ P : AbelianHeightsNs136, P.ConvexMeasureSitesNs2 r k₀ ⌈Real.log 2 / η⌉ →
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
        ∃ ζ : ZmodLogZmodStruct w sc Q (P.convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.ConvexMeasureNs1206 sc Q (P.convex_measure_eq_lem_2594 h η))) := by
  refine ⟨20, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 hH ce
  refine ⟨max (cF + 11) 2500, fun c hc => ?_⟩
  have hcF : cF + 11 ≤ c := le_trans (le_max_left _ _) hc
  have h_le_hyp_13668 : 2500 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η β m r σ₀ _ g q q₁ k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em hY
  have hS := hY.prime_val_lt_lem_2
  have hSt := hY.step
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans hS.prop_fld_1688
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < h := by linarith
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_lt_hyp_1032 := hSt.coeff_eq_lem_930
  have h_le_hyp_12562 := hSt.convex_measure_le_lem_2342
  have h_le_hyp_1548 : η ≤ 1 / 50 := h_le_hyp_12562.trans (by norm_num)
  have h_le_hyp_4388 := hSt.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_eq_hyp_7168 : Θ ^ c ≤ sc.T := hSt.pow_le
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans h_eq_hyp_7168
  have prop_fld_1586 : Θ ≤ sc.T / 4 := by
    have h1 : 4 * Θ ≤ Θ ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h_le_hyp_2796 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans h_eq_hyp_7168
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num] at h2 ⊢
    rwa [Real.pow_rpow_inv_natCast (by linarith) (by norm_num)] at h2
  have h_le_hyp_5486 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have hk₀ : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hY.prop_fld_1722
  have matrix_linear_eq_lem_5150 := hY.exp_le_of_log_lem_10
  have hlk : -((k₀ : ℝ) * η) ≤ Real.log Θ := by
    rw [← Real.log_exp (-((k₀ : ℝ) * η))]
    exact Real.log_le_log (Real.exp_pos _) matrix_linear_eq_lem_5150
  have hw0 : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) h_lt_hyp_1032)
  set K : ℕ := (⌈Real.log 2 / η⌉ - k₀).toNat with h_step_hyp_26958
  have h_ne_hyp_420 : (K : ℤ) = ⌈Real.log 2 / η⌉ - k₀ := Int.toNat_of_nonneg (by have := hY.prop_fld_1722; omega)
  have h_le_hyp_3118 : (K : ℝ) = ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) - k₀ := by
    have h1 : ((K : ℤ) : ℝ) = ((⌈Real.log 2 / η⌉ - k₀ : ℤ) : ℝ) := by rw [h_ne_hyp_420]
    push_cast at h1
    exact h1
  have hceil : ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have h_le_hyp_7728 : (K : ℝ) * η ≤ Real.log 2 + η + Real.log Θ := by
    have h1 : (K : ℝ) * η < (Real.log 2 / η + 1) * η - k₀ * η := by
      rw [h_le_hyp_3118, sub_mul]; linarith [mul_lt_mul_of_pos_right hceil h_lt_hyp_1032]
    have h2 : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith
  have h_step_hyp_7878 : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have h_exp_le_hyp_66 : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    have h2 : Real.exp η ≤ 1 / (1 - η) := by rw [le_div_iff₀ h1]; exact h_step_hyp_7878
    have h3 : 1 / (1 - η) ≤ 1.0002 := by rw [div_le_iff₀ h1]; linarith
    exact h2.trans h3
  have h_log_le_hyp_678 : Real.exp ((K : ℝ) * η) ≤ 3 * Θ := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 2 + η + Real.log Θ) := Real.exp_le_exp.mpr h_le_hyp_7728
      _ = 2 * Real.exp η * Θ := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by linarith)]
      _ ≤ 3 * Θ := by
          have := mul_le_mul_of_nonneg_right h_exp_le_hyp_66 (by linarith : (0 : ℝ) ≤ Θ)
          linarith
  have h_step_hyp_17040 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_le_hyp_3008 : η⁻¹ ≤ Θ := hSt.eta
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have h_abs_le_hyp_20 : (K : ℝ) ≤ sc.T := by
    have artin_galois_eq_lem_782 : -(k₀ : ℝ) ≤ Real.log Θ * η⁻¹ := by
      rw [le_mul_inv_iff₀ h_lt_hyp_1032]; linarith
    have h1 : (K : ℝ) < Real.log 2 * η⁻¹ + 1 + Real.log Θ * η⁻¹ := by
      rw [h_le_hyp_3118]; linarith [div_eq_mul_inv (Real.log 2) η]
    have h2 : Real.log 2 * η⁻¹ ≤ 0.7 * Θ := mul_le_mul polynomial_rings_mem_of_mvpoly_poly_lem_170 h_le_hyp_3008 (inv_nonneg.mpr h_lt_hyp_1032.le) (by norm_num)
    have h3 : Real.log Θ * η⁻¹ ≤ (Θ - 1) * Θ := mul_le_mul h_step_hyp_17040 h_le_hyp_3008 (inv_nonneg.mpr h_lt_hyp_1032.le) (by linarith)
    linarith
  have h_ne_zero_hyp_1696 : 0 < h * Real.exp ((k₀ : ℝ) * η) := mul_pos infPlaceFinPlaceDiscrDef (Real.exp_pos _)
  let matrixLinearDef_1292 : CoreArithmeticNs2422 := ⟨h * Real.exp ((k₀ : ℝ) * η), η, K, h_ne_zero_hyp_1696, h_lt_hyp_1032, h_le_hyp_1548⟩
  have h_step_hyp_57952 : matrixLinearDef_1292.β ≤ h := by
    have h1 : Real.exp ((k₀ : ℝ) * η) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_le_mul_of_nonneg_right hk₀ h_lt_hyp_1032.le
      simpa using this)
    show h * Real.exp ((k₀ : ℝ) * η) ≤ h
    exact mul_le_of_le_one_right infPlaceFinPlaceDiscrDef.le h1
  have h_le_hyp_7538 : h ≤ matrixLinearDef_1292.β * Θ := by
    have h1 : Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) = 1 := by rw [← Real.exp_add]; simp
    have h2 : h = h * Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) := by rw [mul_assoc, h1, mul_one]
    show h ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ
    calc h = _ := h2
      _ ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 h_ne_zero_hyp_1696.le
  have h_le_hyp_5008 : h ≤ matrixLinearDef_1292.β * sc.T := h_le_hyp_7538.trans (mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_1696.le)
  have h_step_hyp_55652 : sc.T ^ cF ≤ matrixLinearDef_1292.β := by
    have h1 : sc.T ^ cF * sc.T ≤ sc.T ^ c := by rw [← pow_succ]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
    have h2 : sc.T ^ cF * sc.T ≤ matrixLinearDef_1292.β * sc.T := (h1.trans hS.prop_fld_1688).trans h_le_hyp_5008
    exact le_of_mul_le_mul_right h2 val_fld_2864
  have h_le_hyp_13194 : (1 : ℝ) ≤ matrixLinearDef_1292.β * sc.T := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ val_fld_5822).trans h_step_hyp_55652) val_fld_5822
  have h_le_hyp_1008 : matrixLinearDef_1292.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right h_step_hyp_57952 val_fld_2864.le
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, n ≤ c → (matrixLinearDef_1292.β * sc.T) ^ n ≤ (h * sc.T) ^ c := fun n hn =>
    (pow_le_pow_left₀ (by linarith) h_le_hyp_1008 n).trans (pow_le_pow_right₀ h_mem_hyp_2814 hn)
  have hW : ArtinGaloisNs1314 cF sc matrixLinearDef_1292 sc.T := by
    refine ⟨h_abs_le_hyp_20, h_log_le_hyp_678.trans (by linarith), h_step_hyp_55652, (deriv_coeff_nat_deg_le_lem_6 cF (by omega)).trans hS.convex_measure_le_lem_1784,
      (deriv_coeff_nat_deg_le_lem_6 cF (by omega)).trans hS.prop_fld_1558, hS.prop_fld_1294, ?_, hS.artin_galois_le_lem_1012⟩
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    refine ⟨h1, h2.trans ?_⟩
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (matrixLinearDef_1292.β * sc.T) ^ cF ≤ sc.G := (deriv_coeff_nat_deg_le_lem_6 cF (by omega)).trans hS.prop_fld_2206
  have hτ : matrixLinearDef_1292.β⁻¹ ≤ sc.τ := by
    have h1 : h * sc.T⁻¹ ≤ matrixLinearDef_1292.β := by rw [← div_eq_mul_inv, div_le_iff₀ val_fld_2864]; exact h_le_hyp_5008
    have h2 := inv_anti₀ (by positivity) h1
    exact (h2.trans (le_of_eq (by rw [mul_inv, inv_inv, mul_comm]))).trans hS.prop_fld_2040
  have hrn : r ≤ sc.n := by exact_mod_cast hY.r_le
  have h_step_hyp_23306 : ∀ P : AbelianHeightsNs136, P.ConvexMeasureSitesNs2 r k₀ ⌈Real.log 2 / η⌉ → ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 →
      Real.log Q ≤ sc.T → Nonempty (w.ConvexMeasureNs1206 sc Q (P.convex_measure_eq_lem_2594 h η)) := by
    intro P hP Q _ hQ h_le_hyp_7830
    have h_log_eq_hyp_20 : (P.shift (-k₀)).ConvexMeasureSitesNs2 r 0 (⌈Real.log 2 / η⌉ - k₀) := by
      refine ⟨fun k => hP.1 (k - -k₀), fun j k => hP.2.1 j (k - -k₀), fun j k hj => hP.2.2.1 j (k - -k₀) hj,
        fun j k coeff_ne_zero_of_val_lem => ?_⟩
      obtain ⟨a, b⟩ := hP.2.2.2 j (k - -k₀) coeff_ne_zero_of_val_lem
      constructor <;> omega
    have hst : (P.shift (-k₀)).convex_measure_eq_lem_2594 (h * Real.exp ((k₀ : ℝ) * η)) η = P.convex_measure_eq_lem_2594 h η := by
      rw [← AbelianHeightsNs136.exp_eq_lem_48 P h_ne_zero_hyp_1696 h_lt_hyp_1032 (-k₀)]
      congr 1
      rw [mul_assoc, ← Real.exp_add, show (k₀ : ℝ) * η + ((-k₀ : ℤ) : ℝ) * η = 0 by push_cast; ring,
        Real.exp_zero, mul_one]
    have hon : matrixLinearDef_1292.CoreArithmeticNs2604 (P.convex_measure_eq_lem_2594 h η) := by
      have h1 := AbelianHeightsNs136.convex_measure_le_lem_3280 h_log_eq_hyp_20 matrixLinearDef_1292 le_rfl (show ⌈Real.log 2 / η⌉ - k₀ ≤ ((K : ℕ) : ℤ) from h_ne_hyp_420.ge)
      rwa [show matrixLinearDef_1292.β = h * Real.exp ((k₀ : ℝ) * η) from rfl, show matrixLinearDef_1292.η = η from rfl, hst] at h1
    have h_step_hyp_3472 : P.ConvexMeasureSitesNs2 sc.n k₀ ⌈Real.log 2 / η⌉ :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hrn.trans hj), hP.2.2.2⟩
    have h_val_hyp_138 : ∀ j μ, P.convex_measure_eq_lem_2594 h η j μ ≤ 1 := by
      intro j μ; unfold AbelianHeightsNs136.convex_measure_eq_lem_2594; split_ifs
      · exact hP.2.1 _ _
      · exact zero_le_one
    have h_mem_hyp_2608 : 0 ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [sc.combinatorics_graph_le_lem_1878]) _
    have h_eq_hyp_6618 : sc.Y ^ sc.n * (matrixLinearDef_1292.β * sc.T) ^ cF ≤ Q := by
      have h1 : (matrixLinearDef_1292.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ c := by
        calc (matrixLinearDef_1292.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ cF * (h * sc.T) ^ 11 :=
              mul_le_mul (pow_le_pow_left₀ (by linarith) h_le_hyp_1008 _) (pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740) _)
                (by positivity) (by positivity)
          _ = (h * sc.T) ^ (cF + 11) := by rw [pow_add]
          _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_2814 hcF
      have h2 : sc.Y ^ sc.n * (matrixLinearDef_1292.β * sc.T) ^ cF * sc.T ^ 11 ≤ Q * sc.T ^ 11 := by
        calc _ = sc.Y ^ sc.n * ((matrixLinearDef_1292.β * sc.T) ^ cF * sc.T ^ 11) := by ring
          _ ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := mul_le_mul_of_nonneg_left     h1 h_mem_hyp_2608
          _ ≤ q₁ := hY.val_fld_3666
          _ ≤ Q * sc.T ^ 11 := hQ
      exact le_of_mul_le_mul_right h2 (by positivity)
    exact hF w sc matrixLinearDef_1292 hW hG hS.polynomial_rings_iff_lem_178 hτ (P.convex_measure_eq_lem_2594 h η) Q (AbelianHeightsNs136.measurable_lt_lem_22 h_step_hyp_3472 h η) hon h_val_hyp_138 h_eq_hyp_6618 h_le_hyp_7830
  have h_step_hyp_56632 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := by
    refine ⟨?_, hSt.coreArithmeticDef_1150.trans h_le_hyp_2796, ?_⟩
    · have h0 : (10 : ℝ) ^ 2 ≤ Θ := by norm_num; linarith
      calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := (pow_mul (10 : ℝ) 2 2500 :)
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) h0 2500
        _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_hyp_10286 h_le_hyp_13668
        _ ≤ sc.T := h_eq_hyp_7168
    · rw [hS.polynomial_rings_iff_lem_178, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg val_fld_2864.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hce)
  refine ⟨h_step_hyp_56632, fun P hP => ⟨fun Q _ hQ h_le_hyp_7830 => ?_, fun Q _ hQ h_le_hyp_7830 => h_step_hyp_23306 P hP Q hQ (h_le_hyp_7830.trans h_le_hyp_5486)⟩⟩
  obtain ⟨J⟩ := h_step_hyp_23306 P hP Q hQ (h_le_hyp_7830.trans (prop_fld_1586.trans (by linarith)))
  obtain ⟨ζ, -, hζ⟩ := ArtinDedekindLSeries.ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 h_step_hyp_56632 (h_le_hyp_7830.trans h_le_hyp_2796) J
  exact ⟨ζ, hζ⟩

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038.CoreArithmeticNs3506
