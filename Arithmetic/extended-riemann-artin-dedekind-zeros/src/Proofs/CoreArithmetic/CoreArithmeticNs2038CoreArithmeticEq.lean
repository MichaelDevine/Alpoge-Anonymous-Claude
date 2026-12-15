module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs2038MatrixLinearNs104
public import Proofs.CoreArithmetic.CoreArithmeticNs2038AbsLe340
public import Proofs.CoreArithmetic.CoreArithmeticNs3506LogExists6
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs756CoreArithmeticEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs562ZmodEq1066
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs796ExpEventuallyTendsto

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

set_option maxHeartbeats 800000 in
theorem core_arithmetic_eq_lem_10226 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 : ℕ) (C : ℝ), ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ∀ Y : CoreArithmeticStruct356 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2))
      (fun α => IsLogLePred52 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em,
    ∀ ζ₁ : ∀ α : σ₀ × Fin (r + 1), ZmodLogZmodStruct w sc q₁ ((primePrimeDef_36 r η k₀ α.2).convex_measure_eq_lem_2594 h η), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₁ α)) →
      Le IsZmodZmodEqPred20 (coreArithmeticDef_994 q₁ Y.y) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ₁ α).toConvexMeasureNs1988)
        ((C * δ₁ + C * em + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_step_hyp_17068, h_step_hyp_22396⟩ := CoreArithmeticNs3506.log_exists_lem_6 hH
  refine ⟨h_step_hyp_17068, 10, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := h_step_hyp_22396 ce hce
  refine ⟨c₁ + 2500, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y h_step_hyp_50276 h_step_hyp_4062
  obtain ⟨hT, hcell⟩ := hc₁ c (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := H.step.ge
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) H.step.pow_le
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_hyp_10286) deriv_coeff_nat_deg_le_lem_6
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := by linarith
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 val_fld_2864 (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact deriv_coeff_nat_deg_le_lem_6
  have h_le_hyp_5212 : Θ ^ 20 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 val_fld_2864 (by norm_num),
      show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact deriv_coeff_nat_deg_le_lem_6
  have prop_fld_1586 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by nlinarith) key
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names prop_fld_1586
  have polynomial_rings_eq_lem_1442 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_ne_zero_hyp_1600 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have h_le_hyp_2766 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_ne_zero_hyp_1600.le (one_le_pow₀ val_fld_5822)) H.val_fld_4388
  have h_log_hyp_70 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.log_le_fld_12 prop_fld_1586
  have h_log_le_hyp_402 : Real.log q₁ ≤ Θ := le_trans (Real.log_le_log h_ne_zero_hyp_1600 h_le_hyp_2766) H.log_le_fld_12
  have h_le_hyp_7342 : (q₁ : ℝ) ≤ q₁ * sc.T ^ 11 := le_mul_of_one_le_right h_ne_zero_hyp_1600.le (one_le_pow₀ val_fld_5822)
  have h_le_hyp_7306 : (q₁ : ℝ) ≤ q * sc.T ^ 11 := le_trans h_le_hyp_2766 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ val_fld_5822))
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) H.prime_val_lt_lem_2.prop_fld_1688
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ :=
    le_trans (Real.log_le_log h_lt_hyp_1728 (le_mul_of_one_le_left val_fld_2864 h_step_hyp_26740)) H.step.hT
  have hY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.artin_galois_eq_of_sum_lem_26
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
    have h_step_hyp_49020 := (sc.computable_exists_lem_38 P hP).2
    linarith
  have h_le_hyp_4166 : sc.T ^ 20 ≤ (q₁ : ℝ) := by
    have a1 : sc.T ^ 20 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
    have a2 : sc.T ^ c ≤ (h * sc.T) ^ c := pow_le_pow_left₀ val_fld_2864 (le_mul_of_one_le_left val_fld_2864 h_step_hyp_26740) c
    have a3 : (h * sc.T) ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
      le_mul_of_one_le_left (pow_nonneg (mul_nonneg (by linarith) val_fld_2864) _) (one_le_pow₀ hY)
    linarith [H.val_fld_3666]
  have h_step_hyp_44056 : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one val_fld_2864; linarith
  have h_lt_hyp_1228 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by linarith
  have h_le_hyp_1950 : 0 < ⌈sc.T⌉₊ ^ 10 := pow_pos (Nat.cast_pos.mp h_lt_hyp_1228) 10
  have h_le_hyp_6892 : (2048 : ℝ) ≤ sc.T := le_trans (by nlinarith) (le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num : 2 ≤ 2000)) deriv_coeff_nat_deg_le_lem_6)
  have h_dvd_hyp_224 : ⌈sc.T⌉₊ ^ 10 ≤ q₁ := by
    have : ((⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ q₁ := by
      push_cast
      calc (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ h_lt_hyp_1228.le hN2 10
        _ = 1024 * sc.T ^ 10 := by ring
        _ ≤ sc.T ^ 10 * sc.T ^ 10 := by
          gcongr
          exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_13692 10)
        _ = sc.T ^ 20 := by ring
        _ ≤ q₁ := h_le_hyp_4166
    exact_mod_cast this
  have h_step_hyp_41626 : 1 ≤ q₁ / ⌈sc.T⌉₊ ^ 10 := Nat.div_pos h_dvd_hyp_224 h_le_hyp_1950
  haveI : NeZero (q₁ / ⌈sc.T⌉₊ ^ 10) := ⟨by omega⟩
  have h_le_hyp_10914 : (1 : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by exact_mod_cast h_step_hyp_41626
  have h_eq_hyp_8490 : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ q₁ := by
    have hm : q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 ≤ q₁ := Nat.div_mul_le_self q₁ _
    calc ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by
          gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ q₁ := by exact_mod_cast hm
  have h2' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    have hlt := Nat.lt_div_mul_add (a := q₁) h_le_hyp_1950
    have hlt' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 + (⌈sc.T⌉₊ : ℝ) ^ 10 := by
      have := (Nat.cast_le (α := ℝ)).mpr hlt.le
      push_cast at this
      exact this
    have h_le_hyp_4618 : (0 : ℝ) ≤ (⌈sc.T⌉₊ : ℝ) ^ 10 := by positivity
    have h_le_hyp_4656 : (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ h_lt_hyp_1228.le hN2 10
    have h_ne_zero_hyp_2010 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc (q₁ : ℝ) ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by nlinarith
      _ ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2 * sc.T) ^ 10 := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2048 * sc.T ^ 10) := by ring
      _ ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (sc.T * sc.T ^ 10) := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by ring
  have h_eq_hyp_9622 : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 4 ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (by positivity)) h_eq_hyp_8490
  have h_log_hyp_32 : Real.log ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (le_trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ val_fld_5822)) h_eq_hyp_8490))
      h_log_le_hyp_402
  haveI : NeZero (q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne q) h_le_hyp_1950.ne'⟩
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
  have h_log_hyp_436 : Real.log ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_log_le_hyp_632 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 1 + Θ := by
      calc Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log (2 * sc.T) := Real.log_le_log h_lt_hyp_1228 hN2
        _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 1 + Θ := add_le_add (le_trans Real.log_two_lt_d9.le (by norm_num)) h_log_height_hyp_12
    push_cast
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have := H.log_le_fld_12
    push_cast
    nlinarith
  have h_le_hyp_12834 : (q₁ : ℝ) ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    refine le_trans h_le_hyp_7306 ?_
    gcongr
    exact_mod_cast Nat.le_mul_of_pos_right q h_le_hyp_1950
  set q₁' := q₁ / ⌈sc.T⌉₊ ^ 10 with h_step_hyp_31286
  set Q₂ := q * ⌈sc.T⌉₊ ^ 10 with h_step_hyp_8268
  have h_step_hyp_7150 : ∀ i : ℕ, (IsLogLePred52 r η k₀ i).ConvexMeasureSitesNs2 r k₀ ⌈Real.log 2 / η⌉ :=
    fun i => CombinatoricsGraphNs756.log_prop_lem_22 r H.prop_fld_2116 H.val_fld_6058 H.prop_fld_1722 i
  have matrix_linear_mem_lem_2818 : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
      ∃ ζ : ZmodLogZmodStruct w sc Q (fun j μ => f ((IsLogLePred52 r η k₀ i).convex_measure_eq_lem_2594 h η j μ)), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro i f core_arithmetic_eq_zero_lem_46 hfm hf1 Q _ hQ h_le_hyp_7830
    have := (hcell _ (CombinatoricsGraphNs756.convex_measure_eq_of_mono_lem_22 (h_step_hyp_7150 i) f core_arithmetic_eq_zero_lem_46 hfm fun x hx => le_trans (hfm hx) hf1)).1 Q hQ h_le_hyp_7830
    rwa [CombinatoricsGraphNs756.core_arithmetic_eq_lem_19516 _ f core_arithmetic_eq_zero_lem_46] at this
  have h_step_hyp_53634 : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.ConvexMeasureNs1206 sc Q (fun j μ => f ((IsLogLePred52 r η k₀ i).convex_measure_eq_lem_2594 h η j μ))) := by
    intro i f core_arithmetic_eq_zero_lem_46 hfm hf1 Q _ hQ h_le_hyp_7830
    have := (hcell _ (CombinatoricsGraphNs756.convex_measure_eq_of_mono_lem_22 (h_step_hyp_7150 i) f core_arithmetic_eq_zero_lem_46 hfm fun x hx => le_trans (hfm hx) hf1)).2 Q hQ h_le_hyp_7830
    rwa [CombinatoricsGraphNs756.core_arithmetic_eq_lem_19516 _ f core_arithmetic_eq_zero_lem_46] at this
  have nn : ∀ {a b : ℝ≥0}, (a : ℝ) ≤ b → a ≤ b := fun h => NNReal.coe_le_coe.mp h
  have ideal_iff_lem_78 : Monotone fun x : ℝ≥0 => x := monotone_id
  have polynomial_rings_le_lem_1280 : Monotone fun x : ℝ≥0 => 1 / 2 * x := fun a b hab => by dsimp only; gcongr
  have mM : Monotone fun x : ℝ≥0 => min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have idealDef_180 : Monotone fun x : ℝ≥0 => 1 / 2 * x - 1 / 10 := fun a b hab => by dsimp only; gcongr
  have h_mono_hyp_26 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have kappa10 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have h_mono_hyp_4 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + (1 / 2 * x - 1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have h_mono_hyp : Monotone fun x : ℝ≥0 => 1 / 2 * (x + 1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have h_mem_hyp_4180 : Monotone fun x : ℝ≥0 => 10 * min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have h_mono_hyp_20 : Monotone fun x : ℝ≥0 => 1 / 2 * (min (1 / 2 * x) (1 / 10) + 10 * min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have mvpoly_poly_card_le_lem_30 : (1 / 2 * 1 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have bM : min (1 / 2 * 1 : ℝ≥0) (1 / 10) ≤ 1 := le_trans (min_le_right _ _) (nn (by norm_num))
  have artinGaloisDef_1354 : (1 / 2 * 1 - 1 / 10 : ℝ≥0) ≤ 1 := le_trans tsub_le_self mvpoly_poly_card_le_lem_30
  have h_le_hyp_524 : (1 / 2 * (1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have kappa6 : (1 / 2 * (1 / 2 * 1 + min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have h_le_hyp_2754 : (1 / 2 * (1 / 2 * 1 + (1 / 2 * 1 - 1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact tsub_le_self) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 2 * 1) : ℝ≥0) : ℝ) ≤ 1))
  have h_le_hyp_10094 : (1 / 2 * (1 + 1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have IsCoreArithmeticLePred324 : (10 * min (1 / 2 * 1) (1 / 10) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((10 * (1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have h_le_hyp_14458 : (1 / 2 * (min (1 / 2 * 1) (1 / 10) + 10 * min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _)
      (nn (by norm_num : ((1 / 2 * (1 / 10 + 10 * (1 / 10)) : ℝ≥0) : ℝ) ≤ 1))
  choose ζ₁ hζ₁ using fun α : σ₀ × Fin (r + 1) =>
    (matrix_linear_mem_lem_2818 α.2 _ rfl ideal_iff_lem_78 (le_refl _) q₁ h_le_hyp_7342 h_log_le_hyp_402 :
      ∃ ζ : ZmodLogZmodStruct w sc q₁ ((IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ)
  choose h_step_hyp_22256 h_step_hyp_34308 using fun α : σ₀ × Fin (r + 1) =>
    (matrix_linear_mem_lem_2818 α.2 _ (by simp) polynomial_rings_le_lem_1280 mvpoly_poly_card_le_lem_30 q₁ h_le_hyp_7342 h_log_le_hyp_402 :
      ∃ ζ : ZmodLogZmodStruct w sc q₁ ((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ)
  choose h_step_hyp_16098 h_step_hyp_38122 using fun α : σ₀ × Fin (r + 1) =>
    (matrix_linear_mem_lem_2818 α.2 _ (by simp) h_mono_hyp h_le_hyp_10094 q₁ h_le_hyp_7342 h_log_le_hyp_402 :
      ∃ ζ : ZmodLogZmodStruct w sc q₁ ((1 / 2 : ℝ≥0) • ((IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η +
        (1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η)), ConvexMeasureNs1482.AbsZmodStruct2 ζ)
  choose h_mem_hyp_3510 h_step_hyp_55724 using fun α : σ₀ × Fin (r + 1) =>
    (matrix_linear_mem_lem_2818 α.2 _ (by simp) mM bM q₁ h_le_hyp_7342 h_log_le_hyp_402 :
      ∃ ζ : ZmodLogZmodStruct w sc q₁ (fun m μ => min (((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ) (1 / 10 : ℝ≥0)),
        ConvexMeasureNs1482.AbsZmodStruct2 ζ)
  choose h_step_hyp_34244 h_mem_hyp_586 using fun α : σ₀ × Fin (r + 1) =>
    (matrix_linear_mem_lem_2818 α.2 _ (by simp) idealDef_180 artinGaloisDef_1354 q₁' h2' h_log_hyp_32 :
      ∃ ζ : ZmodLogZmodStruct w sc q₁' (fun m μ => ((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ - (1 / 10 : ℝ≥0)),
        ConvexMeasureNs1482.AbsZmodStruct2 ζ)
  choose h_step_hyp_51178 h_step_hyp_27628 using fun α : σ₀ × Fin (r + 1) =>
    (matrix_linear_mem_lem_2818 α.2 _ (by simp) idealDef_180 artinGaloisDef_1354 q₁ h_le_hyp_7342 h_log_le_hyp_402 :
      ∃ ζ : ZmodLogZmodStruct w sc q₁ (fun m μ => ((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ - (1 / 10 : ℝ≥0)),
        ConvexMeasureNs1482.AbsZmodStruct2 ζ)
  choose h_step_hyp_31744 h_step_hyp_3042 using fun α : σ₀ × Fin (r + 1) =>
    (matrix_linear_mem_lem_2818 α.2 _ (by simp) h_mono_hyp_26 h_le_hyp_524 q₁ h_le_hyp_7342 h_log_le_hyp_402 :
      ∃ ζ : ZmodLogZmodStruct w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η)), ConvexMeasureNs1482.AbsZmodStruct2 ζ)
  choose h_step_hyp_44546 h_step_hyp_40662 using fun α : σ₀ × Fin (r + 1) =>
    (matrix_linear_mem_lem_2818 α.2 _ (by simp) kappa10 kappa6 q₁ h_le_hyp_7342 h_log_le_hyp_402 :
      ∃ ζ : ZmodLogZmodStruct w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ) (1 / 10 : ℝ≥0))), ConvexMeasureNs1482.AbsZmodStruct2 ζ)
  choose h_step_hyp_18828 h_step_hyp_13468 using fun α : σ₀ × Fin (r + 1) =>
    (matrix_linear_mem_lem_2818 α.2 _ (by simp) h_mono_hyp_4 h_le_hyp_2754 q₁ h_le_hyp_7342 h_log_le_hyp_402 :
      ∃ ζ : ZmodLogZmodStruct w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ - (1 / 10 : ℝ≥0))), ConvexMeasureNs1482.AbsZmodStruct2 ζ)
  choose h_step_hyp_9252 h_step_hyp_7312 using fun α : σ₀ × Fin (r + 1) =>
    (matrix_linear_mem_lem_2818 α.2 _ (by simp) h_mono_hyp_20 h_le_hyp_14458 q₁ h_le_hyp_7342 h_log_le_hyp_402 :
      ∃ ζ : ZmodLogZmodStruct w sc q₁ ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ) (1 / 10 : ℝ≥0))),
        ConvexMeasureNs1482.AbsZmodStruct2 ζ)
  have PolynomialRingsNs1144 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_hyp_53634 α.2 _ rfl ideal_iff_lem_78 (le_refl _) q h_le_hyp_7306 h_log_hyp_70 : Nonempty (w.ConvexMeasureNs1206 sc q ((IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η)))
  have CoreArithmeticNs1604 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_hyp_53634 α.2 _ (by simp) polynomial_rings_le_lem_1280 mvpoly_poly_card_le_lem_30 q h_le_hyp_7306 h_log_hyp_70 :
      Nonempty (w.ConvexMeasureNs1206 sc q ((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η)))
  have h_eq_hyp_7174 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_hyp_53634 α.2 _ (by simp) h_mono_hyp h_le_hyp_10094 q h_le_hyp_7306 h_log_hyp_70 :
      Nonempty (w.ConvexMeasureNs1206 sc q ((1 / 2 : ℝ≥0) • ((IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η +
        (1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η))))
  have h_eq_hyp_9372 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_hyp_53634 α.2 _ (by simp) mM bM q h_le_hyp_7306 h_log_hyp_70 :
      Nonempty (w.ConvexMeasureNs1206 sc q (fun m μ => min (((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ) (1 / 10 : ℝ≥0))))
  have h_eq_hyp_7870 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_hyp_53634 α.2 _ (by simp) mM bM Q₂ h_le_hyp_12834 h_log_hyp_436 :
      Nonempty (w.ConvexMeasureNs1206 sc Q₂ (fun m μ => min (((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ) (1 / 10 : ℝ≥0))))
  have FS := fun α : σ₀ × Fin (r + 1) =>
    (h_step_hyp_53634 α.2 _ (by simp) idealDef_180 artinGaloisDef_1354 q h_le_hyp_7306 h_log_hyp_70 :
      Nonempty (w.ConvexMeasureNs1206 sc q (fun m μ => ((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ - (1 / 10 : ℝ≥0))))
  have h_eq_hyp_9316 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_hyp_53634 α.2 _ (by simp) h_mono_hyp_26 h_le_hyp_524 q h_le_hyp_7306 h_log_hyp_70 :
      Nonempty (w.ConvexMeasureNs1206 sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η))))
  have h_eq_hyp_9118 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_hyp_53634 α.2 _ (by simp) kappa10 kappa6 q h_le_hyp_7306 h_log_hyp_70 :
      Nonempty (w.ConvexMeasureNs1206 sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ) (1 / 10 : ℝ≥0)))))
  have h_eq_hyp_6862 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_hyp_53634 α.2 _ (by simp) h_mono_hyp_4 h_le_hyp_2754 q h_le_hyp_7306 h_log_hyp_70 :
      Nonempty (w.ConvexMeasureNs1206 sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ - (1 / 10 : ℝ≥0)))))
  have PolynomialRingsNs1114 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_hyp_53634 α.2 _ (by simp) h_mem_hyp_4180 IsCoreArithmeticLePred324 q h_le_hyp_7306 h_log_hyp_70 :
      Nonempty (w.ConvexMeasureNs1206 sc q ((10 : ℝ≥0) •
        fun m μ => min (((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ) (1 / 10 : ℝ≥0))))
  have h_eq_hyp_7042 := fun α : σ₀ × Fin (r + 1) =>
    (h_step_hyp_53634 α.2 _ (by simp) h_mono_hyp_20 h_le_hyp_14458 q h_le_hyp_7306 h_log_hyp_70 :
      Nonempty (w.ConvexMeasureNs1206 sc q ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ) (1 / 10 : ℝ≥0)))))
  have L1 := Y.upper ζ₁ hζ₁
  have h_step_hyp_51702 : Le IsZmodZmodEqPred20 Y.y (ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ₁ α).toConvexMeasureNs1988))
      (δ₁ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) :=
    ⟨L1.1, fun A X h_log_hyp_334 => by simpa only [CombinatoricsGraphNs756.combinatorics_graph_eq_lem_412] using L1.2 A X h_log_hyp_334⟩
  have N2 := CombinatoricsGraphNs756.card_eq_lem_188 (1 / 2) (F := fun α => (ζ₁ α).toConvexMeasureNs1988) (G := fun α => (h_step_hyp_22256 α).toConvexMeasureNs1988)
    (fun α => ConvexMeasureNs1482.convex_measure_prop_of_log_lem_18 (1 / 2) (Q := q) H.val_fld_4388 h_log_hyp_70 hT (PolynomialRingsNs1144 α).some (CoreArithmeticNs1604 α).some (h_eq_hyp_7174 α).some (h_step_hyp_38122 α)
      (hζ₁ α) (h_step_hyp_34308 α))
  have L2 := convex_measure_prop_lem_1752 h_step_hyp_51702 N2
  have ArtinGaloisNs1838 := ConvexMeasureNs1482.convex_measure_prop_of_card_zmod_lem_6 (q' := fun _ => q₁) (q₁ := fun _ => q₁) (q₁' := fun _ => q₁') (1 / 10) Y.y
    (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_22256 α).toConvexMeasureNs1988) L2 Y.mod hT hσ (fun _ => H.val_fld_4388) (fun _ => h_eq_hyp_8490) (fun _ => h_eq_hyp_8490)
  have h_ne_zero_hyp_2022 : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have : (sc.T)⁻¹ ≤ (1 / 10 : ℝ) := by
      rw [inv_le_comm₀ h_lt_hyp_1728 (by norm_num)]
      norm_num
      linarith
    exact_mod_cast this
  have h_le_hyp_10488 : (1 / 10 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have ArtinGaloisNs2224 := ConvexMeasureNs1482.card_le_lem_582 (q := fun _ : σ₀ × Fin (r + 1) => q₁) (q' := fun _ => q₁') (Q := fun _ => q)
    (a := fun α => (1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) (θ := 1 / 10) h_ne_zero_hyp_2022 h_le_hyp_10488 hT hσ
    h_step_hyp_22256 h_mem_hyp_3510 h_step_hyp_34244 h_step_hyp_51178 h_step_hyp_34308 h_step_hyp_55724 h_mem_hyp_586 h_step_hyp_27628 h_step_hyp_31744 h_step_hyp_44546 h_step_hyp_18828 h_step_hyp_3042 h_step_hyp_40662 h_step_hyp_13468 (fun _ => h_eq_hyp_9622) (fun _ => H.val_fld_4388)
    (fun _ => h_log_hyp_70) (fun α => ⟨CoreArithmeticNs1604 α, h_eq_hyp_9372 α, FS α⟩) (fun α => ⟨h_eq_hyp_9316 α, h_eq_hyp_9118 α, h_eq_hyp_6862 α⟩) (fun _ => Q₂)
    (fun _ => hQ₂) (fun _ => h_log_hyp_436) h_eq_hyp_7870
  have ConvexMeasureNs386 := convex_measure_prop_lem_1752 ArtinGaloisNs1838 ArtinGaloisNs2224
  have MatrixLinearNs992 := convex_measure_eq_lem_1682 ConvexMeasureNs386 10
  have norm_le_lem_740 : ∀ α : σ₀ × Fin (r + 1), (primePrimeDef_36 r η k₀ α.2).convex_measure_eq_lem_2594 h η =
      (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (IsLogLePred52 r η k₀ α.2).convex_measure_eq_lem_2594 h η) m μ) (1 / 10 : ℝ≥0) := by
    intro α
    rw [core_arithmetic_eq_lem_11812 r H.prop_fld_2116 η k₀ α.2]
    exact CombinatoricsGraphNs756.core_arithmetic_eq_lem_19516 _ (fun x => 10 * min (1 / 2 * x) (1 / 10)) (by simp) h η
  have MatrixLinearNs2642 := CombinatoricsGraphNs756.card_eq_lem_188 (10 : ℝ≥0) (F := fun α => (h_mem_hyp_3510 α).toConvexMeasureNs1988)
    (G := fun α => (CombinatoricsGraphNs756.combinatoricsGraphDef_438 (norm_le_lem_740 α) (h_step_hyp_50276 α)).toConvexMeasureNs1988)
    (fun α => ConvexMeasureNs1482.convex_measure_prop_of_log_lem_18 10 (Q := q) H.val_fld_4388 h_log_hyp_70 hT (h_eq_hyp_9372 α).some (PolynomialRingsNs1114 α).some (h_eq_hyp_7042 α).some (h_step_hyp_7312 α) (h_step_hyp_55724 α)
      (CombinatoricsGraphNs756.combinatorics_graph_prop_lem_1310 (norm_le_lem_740 α) (h_step_hyp_4062 α)))
  have CoreArithmeticNs1968 := convex_measure_prop_lem_1752 MatrixLinearNs992 MatrixLinearNs2642
  have hpi : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (CombinatoricsGraphNs756.combinatoricsGraphDef_438 (norm_le_lem_740 α) (h_step_hyp_50276 α)).toConvexMeasureNs1988) = ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50276 α).toConvexMeasureNs1988 :=
    congrArg ConvexMeasureNs1988.coreArithmeticDef_34 (funext fun α => CombinatoricsGraphNs756.combinatorics_graph_eq_lem_3682 (norm_le_lem_740 α) (h_step_hyp_50276 α))
  rw [hpi] at CoreArithmeticNs1968
  refine polynomial_rings_prop_lem_1776 CoreArithmeticNs1968 ?_
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    haveI := H.nonempty
    infer_instance
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have h_le_hyp_1348 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := Real.rpow_nonneg val_fld_2864 _
  have h_le_hyp_13682 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := Real.rpow_nonneg val_fld_2864 _
  have h_le_hyp_7482 : ConvexMeasureNs1482.tendstoDef sc 2 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_54196 : (1000 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
    have a1 : Θ ^ 2 ≤ Θ ^ 20 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
    have a2 : (1000 : ℝ) ≤ Θ ^ 20 := by nlinarith
    exact le_trans a2 (le_trans h_le_hyp_5212 (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)))
  have h_sum_hyp_8 : 1000 * ConvexMeasureNs1482.tendstoDef sc 3 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    unfold ConvexMeasureNs1482.tendstoDef
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
      rw [← Real.rpow_add h_lt_hyp_1728]
      norm_num
    rw [hsplit, mul_comm (1000 : ℝ)]
    exact mul_le_mul_of_nonneg_left h_step_hyp_54196 (Real.rpow_nonneg val_fld_2864 _)
  have h_sum_le_hyp_90 : 0 ≤ CoreArithmeticNs3798 := by rw [H.val_fld_872]; exact Real.rpow_nonneg val_fld_2864 _
  have h_step_hyp_3802 : CoreArithmeticNs3798 ≤ sc.T ^ 2 := by
    rw [H.val_fld_872]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_5262 : artinGaloisDef_72 ((sc.T ^ 9)⁻¹) CoreArithmeticNs3798 ≤ 2 * (sc.T ^ 2)⁻¹ :=
    CombinatoricsGraphNs796.core_arithmetic_le_lem_2392 h_le_hyp_13692 (by positivity) le_rfl h_sum_le_hyp_90 h_step_hyp_3802
  have h_le_hyp_13916 : 0 ≤ artinGaloisDef_72 ((sc.T ^ 9)⁻¹) CoreArithmeticNs3798 := Real.sqrt_nonneg _
  have h_le_hyp_9626 : h_step_hyp_51048 ≤ sc.T := by
    refine le_trans H.prop_fld_574 ?_
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_hyp_10088 : sc.T⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hκ : h_step_hyp_51048 * artinGaloisDef_72 ((sc.T ^ 9)⁻¹) CoreArithmeticNs3798 ≤ 2 * ConvexMeasureNs1482.tendstoDef sc 3 := by
    calc h_step_hyp_51048 * artinGaloisDef_72 ((sc.T ^ 9)⁻¹) CoreArithmeticNs3798 ≤ sc.T * (2 * (sc.T ^ 2)⁻¹) := mul_le_mul h_le_hyp_9626 h_le_hyp_5262 h_le_hyp_13916 val_fld_2864
      _ = 2 * sc.T⁻¹ := by field_simp
      _ ≤ 2 * ConvexMeasureNs1482.tendstoDef sc 3 := by linarith
  rw [CombinatoricsGraphNs756.sqrt_card_sum_eq_lem_2 (by positivity), CombinatoricsGraphNs756.sqrt_card_sum_eq_lem_2 (by positivity)]
  set s := Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))
  have f1 : em ≤ em * s := le_mul_of_one_le_right H.prop_fld_1982 hs
  have f2 : ConvexMeasureNs1482.tendstoDef sc 3 ≤ ConvexMeasureNs1482.tendstoDef sc 3 * s := le_mul_of_one_le_right h_le_hyp_13682 hs
  have linear_recurrence_eq_lem_228 : ConvexMeasureNs1482.tendstoDef sc 2 * s ≤ ConvexMeasureNs1482.tendstoDef sc 3 * s := mul_le_mul_of_nonneg_right h_le_hyp_7482 (by linarith)
  have linear_recurrence_eq_lem_836 : 1000 * ConvexMeasureNs1482.tendstoDef sc 3 * s ≤ ConvexMeasureNs1482.tendstoDef sc 9 * s := mul_le_mul_of_nonneg_right h_sum_hyp_8 (by linarith)
  have linear_recurrence_eq_lem_360 : 0 ≤ δ₁ * s := mul_nonneg H.prop_fld_2366 (by linarith)
  push_cast
  nlinarith
end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038
