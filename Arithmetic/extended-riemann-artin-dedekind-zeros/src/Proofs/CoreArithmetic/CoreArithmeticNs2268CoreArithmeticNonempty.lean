module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.BaseCoreArithmetic3920
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.CoreArithmetic.CoreArithmeticNs3496CoreArithmeticLePart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodEqBij
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinGaloisNs720ZmodEq264
public import Proofs.CoreArithmetic.CoreArithmeticNs2154Log34
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs556CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs102.CoreArithmeticNs2268

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter

theorem core_arithmetic_nonempty_of_log_lem_2 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ),
    CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R →
    ∀ W : ℕ, (W : ℝ) ≤ N →
    ∃ (Q : ℕ) (_ : NeZero Q), (W : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      ∀ α : MatrixLinearNs1586 κ m, Nonempty (w.ConvexMeasureNs1206 sc Q ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η)) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 hH ce
  refine ⟨max cF (3000 * (cF + 2)), fun C c hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R hS W h_le_hyp_8788
  have hcF : cF ≤ c := le_trans (le_max_left _ _) hc
  have h_eq_hyp_9468 : 3000 * (cF + 2) ≤ c := le_trans (le_max_right _ _) hc
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.core_arithmetic_le_lem_686
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_mem_hyp_874 : ArtinGaloisNs1314 cF sc (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420) sc.T :=
    AnalyticZeroFree.CombinatoricsGraphNs556.combinatorics_graph_prop_lem_716 hS.wide hcF
  have h_le_hyp_2972 : (1 : ℝ) ≤ (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β := (one_le_pow₀ val_fld_5822).trans hS.wide.2.2.1
  have h_le_hyp_5008 : (1 : ℝ) ≤ (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β * sc.T := by nlinarith
  have h_lt_hyp_672 : ((coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β * sc.T) ^ cF ≤ sc.G :=
    (pow_le_pow_right₀ h_le_hyp_5008 hcF).trans hS.prop_fld_1720
  have h_step_hyp_57952 : (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β ≤ h := by
    show h * Real.exp (-(kl * η)) ≤ h
    exact mul_le_of_le_one_right hS.hh.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) hS.hη.le)))
  have h_mem_hyp_3552 : (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β * sc.T ≤ Real.exp Θ := by
    calc (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right h_step_hyp_57952 val_fld_2864.le
      _ = Real.exp (Real.log (h * sc.T)) := (Real.exp_log (mul_pos hS.hh val_fld_2864)).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.log_le_fld_6
  have hY : |sc.Y| ^ sc.n ≤ Real.exp Θ := by
    rcases le_or_gt |sc.Y| 1 with hy | hy
    · exact (pow_le_one₀ (abs_nonneg _) hy).trans (Real.one_le_exp h_le_hyp_6660)
    · have hy0 : 0 < |sc.Y| := by linarith
      calc |sc.Y| ^ sc.n = Real.exp (Real.log (|sc.Y| ^ sc.n)) := (Real.exp_log (pow_pos hy0 _)).symm
        _ = Real.exp (sc.n * Real.log sc.Y) := by rw [Real.log_pow, Real.log_abs]
        _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.log_le_fld_36
  have hN : (N : ℝ) ≤ Real.exp Θ := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log (by exact_mod_cast h0)).symm
        _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.exp_le_lem_612
  have h_step_hyp_21172 : 0 ≤ |sc.Y| ^ sc.n * ((coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β * sc.T) ^ cF := by positivity
  have hzb : |sc.Y| ^ sc.n * ((coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β * sc.T) ^ cF ≤
      Real.exp ((cF + 1) * Θ) := by
    calc |sc.Y| ^ sc.n * ((coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β * sc.T) ^ cF
        ≤ Real.exp Θ * Real.exp Θ ^ cF :=
          mul_le_mul hY (pow_le_pow_left₀ (by linarith) h_mem_hyp_3552 cF) (by positivity) (by positivity)
      _ = Real.exp ((cF + 1) * Θ) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have h_ne_zero_hyp_1368 : (0 : ℝ) < ((W : ℝ) + 1) * sc.T ^ 10 := by positivity
  have hA1 : (1 : ℝ) ≤ (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) := Nat.one_le_cast.2 (Nat.ceil_pos.2 h_ne_zero_hyp_1368)
  have h_mem_hyp_292 : ((W : ℝ) + 1) * sc.T ^ 10 ≤ (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) := Nat.le_ceil _
  have h_eq_hyp_76 : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ ((W : ℝ) + 1) * sc.T ^ 10 + 1 :=
    (Nat.ceil_lt_add_one h_ne_zero_hyp_1368.le).le
  set z := |sc.Y| ^ sc.n * ((coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β * sc.T) ^ cF with hz
  have hBc := Nat.ceil_lt_add_one h_step_hyp_21172
  have h_mem_hyp_4314 := Nat.le_ceil z
  set Q : ℕ := ⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ * (⌈z⌉₊ + 1) with hQ
  have matrix_linear_eq_lem_12664 : (Q : ℝ) = (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) * ((⌈z⌉₊ : ℕ) + 1) := by rw [hQ]; push_cast; ring
  have hB1 : (1 : ℝ) ≤ ((⌈z⌉₊ : ℕ) : ℝ) + 1 := by linarith [(Nat.cast_nonneg ⌈z⌉₊ : (0 : ℝ) ≤ _)]
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    intro h0
    have : (Q : ℝ) = 0 := by exact_mod_cast h0
    rw [matrix_linear_eq_lem_12664] at this
    nlinarith
  haveI : NeZero Q := ⟨h_ne_zero_hyp_604⟩
  have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero h_ne_zero_hyp_604
  have h_le_hyp_8790 : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ Q := by
    rw [matrix_linear_eq_lem_12664]; exact le_mul_of_one_le_right (by linarith) hB1
  have hQz : z ≤ Q := by
    rw [matrix_linear_eq_lem_12664]
    calc z ≤ ((⌈z⌉₊ : ℕ) : ℝ) + 1 := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by linarith) hA1
  have h_mem_hyp_1032 : (Q : ℝ) ≤ 9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ) := by
    have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have hW : (W : ℝ) + 1 ≤ N + 1 := by linarith
    have hA : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ 3 * Real.exp Θ * sc.T ^ 10 := by
      have he1 := Real.one_le_exp h_le_hyp_6660
      calc ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ ((W : ℝ) + 1) * sc.T ^ 10 + 1 := h_eq_hyp_76
        _ ≤ ((N : ℝ) + 2) * sc.T ^ 10 := by nlinarith
        _ ≤ 3 * Real.exp Θ * sc.T ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hB : ((⌈z⌉₊ : ℕ) : ℝ) + 1 ≤ 3 * Real.exp ((cF + 1) * Θ) := by
      have he1 := Real.one_le_exp (mul_nonneg (by positivity : (0 : ℝ) ≤ cF + 1) h_le_hyp_6660)
      linarith
    have e : Real.exp Θ * Real.exp ((cF + 1) * Θ) = Real.exp ((cF + 2 : ℕ) * Θ) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc (Q : ℝ) ≤ (3 * Real.exp Θ * sc.T ^ 10) * (3 * Real.exp ((cF + 1) * Θ)) := by
          rw [matrix_linear_eq_lem_12664]; exact mul_le_mul hA hB (by linarith) (by positivity)
      _ = 9 * sc.T ^ 10 * (Real.exp Θ * Real.exp ((cF + 1) * Θ)) := by ring
      _ = 9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ) := by rw [e]
  have h_log_hyp_64 : Real.log Q ≤ 8 + 10 * Real.log sc.T + (cF + 2 : ℕ) * Θ := by
    have h_eq_hyp_32 : Real.log 9 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)]
    calc Real.log Q ≤ Real.log (9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ)) := Real.log_le_log h_lt_hyp_742 h_mem_hyp_1032
      _ = Real.log 9 + 10 * Real.log sc.T + (cF + 2 : ℕ) * Θ := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_exp]; push_cast; ring
      _ ≤ _ := by linarith
  set u := sc.T ^ (1 / 3000 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_1720 : Θ ^ (cF + 2) ≤ u := by
    have h0 : (0 : ℝ) ≤ Θ ^ (cF + 2) := by positivity
    rw [hu, show (1 / 3000 : ℝ) = (3000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 val_fld_2864.le (by norm_num),
      show (3000 : ℝ) = ((3000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans hS.prop_fld_1952
  have hk : ((cF + 2 : ℕ) : ℝ) ≤ Θ ^ (cF + 2) := by
    have h2 : ((cF + 2 : ℕ) : ℝ) ≤ 2 ^ (cF + 2) := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith [hS.core_arithmetic_le_lem_686]) _)
  have h_step_hyp_36694 : Θ ≤ u := (le_self_pow₀ h_le_hyp_10286 (by omega)).trans h_le_hyp_1720
  have h_eq_hyp_6070 : (10 : ℝ) ^ 4 ≤ u := by
    have h1 : Θ ^ 2 ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
    have h2 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hS.core_arithmetic_le_lem_686 2
    linarith [show (10 : ℝ) ^ 4 = 100 ^ 2 by norm_num]
  have h_log_height_hyp_12 : Real.log sc.T ≤ 3000 * u := by
    have := Real.log_le_rpow_div val_fld_2864.le (by norm_num : (0 : ℝ) < 1 / 3000)
    rw [hu]; linarith [show sc.T ^ (1 / 3000 : ℝ) / (1 / 3000) = 3000 * sc.T ^ (1 / 3000 : ℝ) by ring]
  have hu3 : u ^ 3 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_step_hyp_24474 : ((cF + 2 : ℕ) : ℝ) * Θ ≤ u * u := mul_le_mul (hk.trans h_le_hyp_1720) h_step_hyp_36694 h_le_hyp_6660 hu0
  have e1 : 10 ^ 4 * u ≤ u * u := mul_le_mul_of_nonneg_right h_eq_hyp_6070 hu0
  have e2 : 10 ^ 4 * (u * u) ≤ u ^ 3 := by
    rw [show u ^ 3 = u * (u * u) by ring]; exact mul_le_mul_of_nonneg_right h_eq_hyp_6070 (by positivity)
  have diff_on_diff_exists_lem_8 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [← hu3]; linarith
  have h_log_le_hyp_842 : Real.log Q ≤ sc.T := by
    refine diff_on_diff_exists_lem_8.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  refine ⟨Q, inferInstance, ?_, diff_on_diff_exists_lem_8, fun α => ?_⟩
  · calc (W : ℝ) * sc.T ^ 10 ≤ ((W : ℝ) + 1) * sc.T ^ 10 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := h_mem_hyp_292.trans h_le_hyp_8790
  · obtain ⟨hon, hst, h_val_hyp_138, -⟩ := CoreArithmeticNs2154.core_arithmetic_le_of_log_lem_22 hS.hh hS.hη hS.val_fld_128 hS.ε_pos hS.card_le_lem_534 hS.m_pos hS.log_eq_fld_2
      hS.core_arithmetic_ne_lem_212 α.2
    have h_le_hyp_11268 : sc.Y ^ sc.n * ((coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β * sc.T) ^ cF ≤ Q := by
      refine le_trans ?_ hQz
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (le_abs_self _).trans (abs_pow sc.Y sc.n).le
    exact hF w sc _ h_mem_hyp_874 h_lt_hyp_672 hS.prime_val_lt_lem_2.polynomial_rings_iff_lem_178 hS.prop_fld_1062 _ Q
      ⟨hst.1, hst.2.1, hst.2.2.1, fun k hk => hst.2.2.2 k (le_trans hS.combinatorics_graph_le_lem_680 hk)⟩ hon h_val_hyp_138 h_le_hyp_11268 h_log_le_hyp_842

end ArtinDedekindLSeries.Base.CoreArithmeticNs102.CoreArithmeticNs2268
