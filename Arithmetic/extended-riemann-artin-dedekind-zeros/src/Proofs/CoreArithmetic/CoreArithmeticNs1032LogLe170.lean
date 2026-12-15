module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs562ZmodEq1066

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs3710.CoreArithmeticNs1032

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Base

theorem log_le_lem_170 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ cS c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ),
    CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R →
    ∀ P : AbelianHeightsNs136, P.ConvexMeasureSitesNs2 m (-(kl : ℤ)) val_fld_1420 →
      (∀ (Q : ℕ) [NeZero Q], ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ Real.log Q →
        Real.log Q ≤ sc.T / 4 → Nonempty (w.ConvexMeasureNs1206 sc Q (P.convex_measure_eq_lem_2594 h η))) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : ZmodLogZmodStruct w sc q (P.convex_measure_eq_lem_2594 h η), AbsZmodStruct2 ζ := by
  obtain ⟨h_step_hyp_53090, hce⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.abelian_heights_eq_lem_2442 hH
  refine ⟨h_step_hyp_53090, fun ce h_eq_hyp_4798 => ?_⟩
  obtain ⟨cS, h_mem_hyp_1054⟩ := hce ce h_eq_hyp_4798
  refine ⟨cS, max cS 3, fun C c hc B x w sc h η ε Θ m κ kl val_fld_1420 N R hS P hP => ?_⟩
  have h_le_hyp_3936 : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have hη := hS.hη
  have val_fld_128 := hS.val_fld_128
  have hε := hS.ε_pos
  have hε' := hS.card_le_lem_534
  have hΘ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_13772 := hS.prop_fld_2344
  have h_le_hyp_4440 := hS.prop_fld_134
  have prop_fld_1586 : Θ ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) hc3) hS.prop_fld_1952
  have h_le_hyp_2042 : Θ ^ 3 = Θ * Θ * Θ := by ring
  have h_le_hyp_14926 : 100 * Θ ≤ Θ * Θ := by nlinarith
  have h_step_hyp_47256 : 100 * (Θ * Θ) ≤ Θ * Θ * Θ := by nlinarith
  have h_le_hyp_13692 : 100 ≤ sc.T := by nlinarith
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_step_hyp_32868 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith [show (10 : ℝ)⁻¹ = 1 / 10 by norm_num]
  have h_log_le_hyp_432 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
  have h_log_le_hyp_828 : Real.log ε⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hε)
    linarith
  have h_log_eq_hyp_6 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_log_le_hyp_544 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he1 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h_step_hyp_7878 : Real.exp η ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h_exp_hyp_78 : Real.exp (2 * η) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h_exp_hyp_120 : Real.exp (2 * η) < 2.7182818286 := by
    have := Real.exp_one_lt_d9
    linarith
  have h_ne_hyp_194 : (val_fld_1420 : ℝ) * η < Real.log 2 + η := by
    have h1 : (val_fld_1420 : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.log_eq_fld_2]
      exact Nat.ceil_lt_add_one (div_nonneg h_log_le_hyp_544 hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have artin_galois_exists_lem_838 : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.core_arithmetic_ne_lem_212]
      exact Nat.ceil_lt_add_one (div_nonneg h_log_le_hyp_432 hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h_le_hyp_1144 : (val_fld_1420 : ℝ) ≤ Θ + 1 := by
    have h1 : (val_fld_1420 : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.log_eq_fld_2]
      exact Nat.ceil_lt_add_one (div_nonneg h_log_le_hyp_544 hη.le)
    have h2 : Real.log 2 / η ≤ 1 * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_log_eq_hyp_6.le h_le_hyp_4440 (inv_nonneg.mpr hη.le) (by norm_num)
    linarith
  have h_le_hyp_1036 : (kl : ℝ) ≤ Θ * Θ + 1 := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.core_arithmetic_ne_lem_212]
      exact Nat.ceil_lt_add_one (div_nonneg h_log_le_hyp_432 hη.le)
    have h2 : Real.log ε⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_log_le_hyp_828 h_le_hyp_4440 (inv_nonneg.mpr hη.le) (by linarith)
    linarith
  have core_arithmetic_le_lem_1142 : ⌊8 / ε⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by rw [le_div_iff₀ hε]; linarith)).ne'
  obtain ⟨q₀, h_step_hyp_15492, h_step_hyp_52266, h_log_le_hyp_442⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊8 / ε⌋₊ core_arithmetic_le_lem_1142
  have h_le_hyp_13096 : 8 * ε⁻¹ ≤ (q₀ : ℝ) := by
    have h1 := Nat.lt_floor_add_one (8 / ε)
    have h2 : ((⌊8 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast h_step_hyp_52266
    have h3 : (8 : ℝ) / ε = 8 * ε⁻¹ := div_eq_mul_inv _ _
    linarith
  have h_le_hyp_12682 : (q₀ : ℝ) ≤ 16 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * ((⌊8 / ε⌋₊ : ℕ) : ℝ) := by exact_mod_cast h_log_le_hyp_442
    have h2 := Nat.floor_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hε.le)
    have h3 : (16 : ℝ) / ε = 2 * (8 / ε) := by ring
    linarith
  have h_le_hyp_5092 : (q₀ : ℝ) ≤ sc.T := by
    have h3 : (16 : ℝ) / ε = 16 * ε⁻¹ := by ring
    nlinarith
  have hSup := h_mem_hyp_1054 c h_le_hyp_3936 B x w sc h η m (-(kl : ℤ)) (val_fld_1420 : ℤ) q₀
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hS.prime_val_lt_lem_2 hS.polynomial_rings_exists_lem_300 hη val_fld_128
    (by omega) h_step_hyp_15492 h_le_hyp_5092
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log 2 + Real.log ε⁻¹ + 2 * η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (inv_pos.mpr hε)]
        have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_le_hyp_13692
        have h2 : 8 * ε⁻¹ * (99 / 100) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
          mul_le_mul h_le_hyp_13096 (by linarith) (by norm_num) (by positivity)
        have h3 : 2 * ε⁻¹ * Real.exp (2 * η) ≤ 2 * ε⁻¹ * 2.7182818286 :=
          mul_le_mul_of_nonneg_left h_exp_hyp_120.le (by positivity)
        nlinarith)
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log ε⁻¹ + η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_log (inv_pos.mpr hε)]
        have h1 : ε⁻¹ * Real.exp η ≤ Θ * 3 :=
          mul_le_mul h_le_hyp_13772 (by linarith) (Real.exp_pos _).le (by linarith)
        nlinarith)
    (by
      have hβ := hS.prop_fld_1062
      simp only [coreArithmeticDef_1666] at hβ
      convert hβ using 3 <;> (push_cast; ring))
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log 2 + η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_log (by norm_num)]
        nlinarith)
    (by
      push_cast
      nlinarith)
    hS.combinatorics_graph_le_lem_680 le_rfl le_rfl
  obtain ⟨h_step_hyp_23306, hcell⟩ := hSup P hP
  refine ⟨fun Q h_ne_zero_hyp_604 h_step_hyp_9322 h_le_hyp_5894 => @h_step_hyp_23306 Q h_ne_zero_hyp_604 h_step_hyp_9322 h_le_hyp_5894, fun q polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774 norm_le_lem_540 => @hcell q polynomial_rings_eq_lem_1442 ?_ norm_le_lem_540⟩
  have h_norm_lt_hyp_22 : (0 : ℝ) < 16 / ε := div_pos (by norm_num) hε
  have hpos : 0 < (16 / ε) ^ m * sc.T ^ cS := mul_pos (pow_pos h_norm_lt_hyp_22 m) (pow_pos val_fld_2864 cS)
  have h1 := Real.log_le_log hpos polynomial_rings_eq_lem_774
  rw [Real.log_mul (pow_pos h_norm_lt_hyp_22 m).ne' (pow_pos val_fld_2864 cS).ne', Real.log_pow, Real.log_pow] at h1
  have h_norm_lt_hyp_98 : (0 : ℝ) < q₀ := by exact_mod_cast h_step_hyp_15492.pos
  have hlq := Real.log_le_log h_norm_lt_hyp_98 h_le_hyp_12682
  have h2 : (m : ℝ) * Real.log q₀ ≤ m * Real.log (16 / ε) := mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
  linarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs3710.CoreArithmeticNs1032
