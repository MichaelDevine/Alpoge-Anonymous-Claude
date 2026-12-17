module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Measure.MeasurePrimeExpLe2
public import Proofs.Measure.MeasureZmodDist23

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs6398.FilterExpNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter aux_sym_10207.Base

theorem log_le_lem_87 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ cS c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ),
    AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R →
    ∀ P : aux_sym_2427, P.AuxNs149 m (-(kl : ℤ)) aux_sym_2565 →
      (∀ (Q : ℕ) [NeZero Q], ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ Real.log Q →
        Real.log Q ≤ sc.T / 4 → Nonempty (w.AuxNs3805 sc Q (P.aux_sym_3831 h η))) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : ZmodDistLogStruct2 w sc q (P.aux_sym_3831 h η), ZmodNnrealStruct ζ := by
  obtain ⟨h_step_47002, hce⟩ := aux_sym_10207.aux_sym_5838.aux_sym_8401 hH
  refine ⟨h_step_47002, fun ce h_step_27828 => ?_⟩
  obtain ⟨cS, h_step_13127⟩ := hce ce h_step_27828
  refine ⟨cS, max cS 3, fun C c hc B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS P hP => ?_⟩
  have h_step_14383 : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have hη := hS.hη
  have aux_sym_600 := hS.aux_sym_600
  have hε := hS.ε_pos
  have hε' := hS.aux_sym_4997
  have hΘ := hS.aux_sym_1209
  have h_step_49939 := hS.fld_2933
  have h_step_16228 := hS.fld_144
  have aux_sym_7601 : Θ ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) hc3) hS.fld_2450
  have h_step_7507 : Θ ^ 3 = Θ * Θ * Θ := by ring
  have h_step_54183 : 100 * Θ ≤ Θ * Θ := by nlinarith
  have h_step_41772 : 100 * (Θ * Θ) ≤ Θ * Θ * Θ := by nlinarith
  have h_step_49552 : 100 ≤ sc.T := by nlinarith
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_28972 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith [show (10 : ℝ)⁻¹ = 1 / 10 by norm_num]
  have h_step_21655 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
  have h_step_39972 : Real.log ε⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hε)
    linarith
  have h_step_11388 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_step_27933 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he1 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h_step_6934 : Real.exp η ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h_step_27438 : Real.exp (2 * η) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h_step_42159 : Real.exp (2 * η) < 2.7182818286 := by
    have := Real.exp_one_lt_d9
    linarith
  have h_step_22961 : (aux_sym_2565 : ℝ) * η < Real.log 2 + η := by
    have h1 : (aux_sym_2565 : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.log_fld_28]
      exact Nat.ceil_lt_add_one (div_nonneg h_step_27933 hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have aux_sym_8910 : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.aux_sym_9750]
      exact Nat.ceil_lt_add_one (div_nonneg h_step_21655 hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h_step_4149 : (aux_sym_2565 : ℝ) ≤ Θ + 1 := by
    have h1 : (aux_sym_2565 : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.log_fld_28]
      exact Nat.ceil_lt_add_one (div_nonneg h_step_27933 hη.le)
    have h2 : Real.log 2 / η ≤ 1 * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_step_11388.le h_step_16228 (inv_nonneg.mpr hη.le) (by norm_num)
    linarith
  have h_step_3742 : (kl : ℝ) ≤ Θ * Θ + 1 := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.aux_sym_9750]
      exact Nat.ceil_lt_add_one (div_nonneg h_step_21655 hη.le)
    have h2 : Real.log ε⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_step_39972 h_step_16228 (inv_nonneg.mpr hη.le) (by linarith)
    linarith
  have aux_sym_1930 : ⌊8 / ε⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by rw [le_div_iff₀ hε]; linarith)).ne'
  obtain ⟨q₀, h_step_13674, h_step_46263, h_step_22039⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊8 / ε⌋₊ aux_sym_1930
  have h_step_47204 : 8 * ε⁻¹ ≤ (q₀ : ℝ) := by
    have h1 := Nat.lt_floor_add_one (8 / ε)
    have h2 : ((⌊8 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast h_step_46263
    have h3 : (8 : ℝ) / ε = 8 * ε⁻¹ := div_eq_mul_inv _ _
    linarith
  have h_step_45518 : (q₀ : ℝ) ≤ 16 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * ((⌊8 / ε⌋₊ : ℕ) : ℝ) := by exact_mod_cast h_step_22039
    have h2 := Nat.floor_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hε.le)
    have h3 : (16 : ℝ) / ε = 2 * (8 / ε) := by ring
    linarith
  have h_step_18319 : (q₀ : ℝ) ≤ sc.T := by
    have h3 : (16 : ℝ) / ε = 16 * ε⁻¹ := by ring
    nlinarith
  have hSup := h_step_13127 c h_step_14383 B x w sc h η m (-(kl : ℤ)) (aux_sym_2565 : ℤ) q₀
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hS.aux_sym_4392 hS.aux_sym_4140 hη aux_sym_600
    (by omega) h_step_13674 h_step_18319
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log 2 + Real.log ε⁻¹ + 2 * η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (inv_pos.mpr hε)]
        have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_step_49552
        have h2 : 8 * ε⁻¹ * (99 / 100) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
          mul_le_mul h_step_47204 (by linarith) (by norm_num) (by positivity)
        have h3 : 2 * ε⁻¹ * Real.exp (2 * η) ≤ 2 * ε⁻¹ * 2.7182818286 :=
          mul_le_mul_of_nonneg_left h_step_42159.le (by positivity)
        nlinarith)
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log ε⁻¹ + η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_log (inv_pos.mpr hε)]
        have h1 : ε⁻¹ * Real.exp η ≤ Θ * 3 :=
          mul_le_mul h_step_49939 (by linarith) (Real.exp_pos _).le (by linarith)
        nlinarith)
    (by
      have hβ := hS.fld_1356
      simp only [expDef_50] at hβ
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
    hS.aux_sym_2600 le_rfl le_rfl
  obtain ⟨h_step_20624, hcell⟩ := hSup P hP
  refine ⟨fun Q h_step_17208 h_step_8187 h_step_21208 => @h_step_20624 Q h_step_17208 h_step_8187 h_step_21208, fun q aux_sym_2439 aux_sym_1386 aux_sym_5010 => @hcell q aux_sym_2439 ?_ aux_sym_5010⟩
  have h_step_17156 : (0 : ℝ) < 16 / ε := div_pos (by norm_num) hε
  have hpos : 0 < (16 / ε) ^ m * sc.T ^ cS := mul_pos (pow_pos h_step_17156 m) (pow_pos aux_sym_4786 cS)
  have h1 := Real.log_le_log hpos aux_sym_1386
  rw [Real.log_mul (pow_pos h_step_17156 m).ne' (pow_pos aux_sym_4786 cS).ne', Real.log_pow, Real.log_pow] at h1
  have h_step_54865 : (0 : ℝ) < q₀ := by exact_mod_cast h_step_13674.pos
  have hlq := Real.log_le_log h_step_54865 h_step_45518
  have h2 : (m : ℝ) * Real.log q₀ ≤ m * Real.log (16 / ε) := mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
  linarith

end aux_sym_10207.Base.AuxNs6398.FilterExpNs
