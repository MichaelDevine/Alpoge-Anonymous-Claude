module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogExpIff
public import Proofs.CoreArithmetic.ConvexMeasureNs922LogLe1206

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs2266

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.Base

theorem core_arithmetic_prop_of_log_lem_28 {η : ℝ} {m i kl val_fld_1420 : ℕ} (hη : 0 < η) (hm : 1 ≤ m) (h_ne_hyp_194 : Real.log 2 / η ≤ val_fld_1420) :
    (coreArithmeticDef_2620 η m i).ConvexMeasureSitesNs2 m (-(kl : ℤ)) val_fld_1420 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [coreArithmeticDef_2620, CoreArithmeticNs130.artinGaloisDef_26]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have h1 : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have h2 := div_le_div_of_nonneg_right (by linarith : (i : ℝ) + j ≤ i + j') hm0.le
      linarith
    · exact le_rfl
  · intro j k
    simp only [coreArithmeticDef_2620, CoreArithmeticNs130.artinGaloisDef_26]
    split_ifs
    · rw [Real.toNNReal_le_one]
      have : 0 ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · intro j k hj
    simp only [coreArithmeticDef_2620, CoreArithmeticNs130.artinGaloisDef_26]
    split_ifs
    · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hm0]
      have h1 : (m : ℝ) ≤ j := by exact_mod_cast hj
      have h2 : (0 : ℝ) ≤ i := by positivity
      linarith
    · rfl
  · intro j k coeff_ne_zero_of_val_lem
    have hb : CoreArithmeticNs130.IsExpLePred24 η k := by
      by_contra hb
      exact coeff_ne_zero_of_val_lem (by simp [coreArithmeticDef_2620, hb])
    obtain ⟨h1, h2⟩ := hb
    constructor
    · have core_arithmetic_exists_lem_758 : (0 : ℤ) ≤ k := by
        by_contra hk
        have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        linarith
      omega
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have core_arithmetic_eq_lem_23628 : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have h7 : (k : ℝ) < ((val_fld_1420 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h7

theorem core_arithmetic_nonempty_of_log_lem (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (C : ℕ) (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ),
    CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R →
    ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.ConvexMeasureNs1206 sc Q ((coreArithmeticDef_2620 η m i).convex_measure_eq_lem_2594 h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 hH ce
  refine ⟨max (2 * cF) 1, fun c hc => ?_⟩
  intro C B x w sc h η ε Θ m κ kl val_fld_1420 N R hS Q _ hQ h3 h_log_hyp_64 i
  have h_le_hyp_9988 : 2 * cF ≤ c := le_trans (le_max_left _ _) hc
  have hcF : cF ≤ c := by omega
  have h_step_hyp_62178 := hS.prime_val_lt_lem_2
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_62178.prop_fld_1688
  have infPlaceFinPlaceDiscrDef : 0 < h := hS.hh
  have h_le_hyp_4734 : 1 ≤ h * sc.T := by nlinarith
  have h_lt_hyp_1032 : 0 < η := hS.hη
  have h_le_hyp_1548 : η ≤ 1 / 50 := hS.val_fld_128
  have h_le_hyp_11368 : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
    have h1 := (sc.computable_exists_lem_38 P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ h_le_hyp_4734) h_step_hyp_62178.convex_measure_le_lem_1784
    linarith [h1.1, h1.2]
  have h_step_hyp_46626 : CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred infPlaceFinPlaceDiscrDef h_lt_hyp_1032 h_le_hyp_1548 (-(kl : ℤ)) (val_fld_1420 : ℤ) = hS.measurableDef_6 := by
    simp only [CoreArithmeticNs1966.measurableDef_6, coreArithmeticDef_1666, CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred]
    congr 1
    · push_cast
      ring_nf
    · first
        | omega
        | (rw [show ((val_fld_1420 : ℤ) - -(kl : ℤ)) = ((kl + val_fld_1420 : ℕ) : ℤ) by push_cast; ring]
           exact Int.toNat_natCast _)
  have h_step_hyp_57952 : hS.measurableDef_6.β ≤ h := by
    simp only [CoreArithmeticNs1966.measurableDef_6, coreArithmeticDef_1666]
    have artin_galois_exists_lem_838 : (0 : ℝ) ≤ kl * η := by positivity
    have : Real.exp (-(kl * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have h_ne_zero_hyp_1696 : 0 < hS.measurableDef_6.β := hS.measurableDef_6.val_fld_5168
  have h_ne_hyp_194 : Real.log 2 / η ≤ val_fld_1420 := by rw [hS.log_eq_fld_2]; exact Nat.le_ceil _
  obtain ⟨hIs, hle, h_mem_hyp_1824, -⟩ := CoreArithmeticNs2200.ConvexMeasureNs1724.convex_measure_ne_zero_of_cont_mono_lem (coreArithmeticDef_2620 η m i) (core_arithmetic_prop_of_log_lem_28 h_lt_hyp_1032 hS.m_pos h_ne_hyp_194)
    infPlaceFinPlaceDiscrDef h_lt_hyp_1032 h_le_hyp_1548
  rw [h_step_hyp_46626] at h_mem_hyp_1824
  have h_step_hyp_34870 : ConvexMeasureNs1910 sc.n ((coreArithmeticDef_2620 η m i).convex_measure_eq_lem_2594 h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hS.combinatorics_graph_le_lem_680 hj)⟩
  have h_mem_hyp_3552 : 0 ≤ hS.measurableDef_6.β * sc.T := by positivity
  have hB : (hS.measurableDef_6.β * sc.T) ^ cF ≤ (h * sc.T) ^ cF :=
    pow_le_pow_left₀ h_mem_hyp_3552 (mul_le_mul_of_nonneg_right h_step_hyp_57952 (by linarith)) cF
  have hG : (hS.measurableDef_6.β * sc.T) ^ cF ≤ sc.G := by
    rcases le_total (hS.measurableDef_6.β * sc.T) 1 with h_val_hyp_138 | h_prod_le_hyp_12
    · exact le_trans (pow_le_one₀ h_mem_hyp_3552 h_val_hyp_138) (le_trans (one_le_pow₀ h_le_hyp_4734) h_step_hyp_62178.prop_fld_2206)
    · exact le_trans (pow_le_pow_right₀ h_prod_le_hyp_12 hcF) hS.prop_fld_1720
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by linarith
  have h_step_hyp_32994 : 0 < sc.Y ^ sc.n := by positivity
  have hA : (sc.Y ^ sc.n) ^ 3 ≤ (Q : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) h_ne_zero_hyp_604, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have val_fld_2436 : ((hS.measurableDef_6.β * sc.T) ^ cF) ^ 2 ≤ (Q : ℝ) := by
    calc ((hS.measurableDef_6.β * sc.T) ^ cF) ^ 2 ≤ ((h * sc.T) ^ cF) ^ 2 := pow_le_pow_left₀ (by positivity) hB 2
      _ = (h * sc.T) ^ (2 * cF) := by rw [← pow_mul, Nat.mul_comm cF 2]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_le_hyp_4734 h_le_hyp_9988
      _ ≤ Q := hQ
  have h_step_hyp_34450 : sc.Y ^ sc.n * (hS.measurableDef_6.β * sc.T) ^ cF ≤ Q := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) h_ne_zero_hyp_604.le ?_
    calc (sc.Y ^ sc.n * (hS.measurableDef_6.β * sc.T) ^ cF) ^ 6
        = ((sc.Y ^ sc.n) ^ 3) ^ 2 * (((hS.measurableDef_6.β * sc.T) ^ cF) ^ 2) ^ 3 := by ring
      _ ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hA 2) (pow_le_pow_left₀ (by positivity) val_fld_2436 3)
          (by positivity) (by positivity)
      _ = (Q : ℝ) ^ 5 := by ring
      _ ≤ (Q : ℝ) ^ 6 := pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)
  have h_log_height_hyp_12 : Real.log Q ≤ sc.T := by
    refine le_trans h_log_hyp_64 ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc hS.measurableDef_6 (Full.ConvexMeasureNs392.ConvexMeasureNs922.combinatorics_graph_prop_lem_716 hcF hS.wide) hG h_step_hyp_62178.polynomial_rings_iff_lem_178 hS.prop_fld_1062 _ Q h_step_hyp_34870 h_mem_hyp_1824 hle
    h_step_hyp_34450 h_log_height_hyp_12

end ArtinDedekindLSeries.Base.CoreArithmeticNs2266
