module
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.Measure.MeasureZmodDistLe4
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs1753

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

private theorem integrable_of_measurable_lem_9 {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ μ, 0 ≤ f μ)
    (h1 : ∀ μ, f μ ≤ 1) {Y : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < Y) :
    IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' hg (hf.div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  by_cases h : f μ = 0
  · simp only [h, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
  · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs μ h), Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (h0 μ) hμ0.le), div_eq_mul_inv]
    calc f μ * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr; exact h1 μ
      _ = μ⁻¹ := one_mul _

private theorem of_integrable_nnreal_lem (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0)
    (hi1 : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) * (a m μ - θ : ℝ≥0) / μ) (Set.Ioi 0))
    (aux_sym_3241 : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) / μ) (Set.Ioi 0)) :
    integralNnrealFinsetDef n a (fun m μ => a m μ - θ) =
      integralNnrealFinsetDef n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) + θ * integralNnrealFinsetDef_3 n (fun m μ => a m μ - θ) := by
  unfold integralNnrealFinsetDef integralNnrealFinsetDef_3
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul, ← integral_add (hi1 m) ((aux_sym_3241 m).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  rcases le_total θ (a m μ) with h | h
  · simp only [NNReal.coe_sub h]
    ring
  · simp only [tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring

private theorem aux_le_lem_5092 {T N θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hN : N ≤ T ^ (1 / 2000 : ℝ))
    (h_step_54337 : 0 ≤ θ) (hθ : θ ≤ 1) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) + 10 * T ^ (-((1 / 3 : ℝ) ^ 1)) * N + θ * (1 / T) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  set s := T ^ (-(1 / 3 : ℝ) + 1 / 2000) with hs
  have hs0 : 0 ≤ s := by positivity
  have he1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ s := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have he0 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by positivity
  have heN : T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ s := by
    have hN' : N ≤ T ^ (1 / 2000 : ℝ) := hN
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hN' he0
      _ = s := by rw [hs, ← Real.rpow_add aux_sym_4786]; norm_num
  have hinv : 1 / T ≤ s := by
    rw [hs, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_24697 : θ * (1 / T) ≤ s := by
    have : 0 ≤ 1 / T := by positivity
    nlinarith
  have h12 : (12 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : (12 : ℝ) ^ (100 : ℝ) ≤ T := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine le_trans ?_ hT
      calc (12 : ℝ) ^ (100 : ℕ) ≤ (10 : ℝ) ^ (200 : ℕ) := by norm_num
        _ ≤ (10 : ℝ) ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc (12 : ℝ) = ((12 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), show (100 : ℝ) * (1 / 100) = 1 by norm_num, Real.rpow_one]
      _ ≤ T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hfin : T ^ (1 / 100 : ℝ) * s ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    rw [hs, ← Real.rpow_add aux_sym_4786]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  nlinarith

theorem le_of_zmod_log_lem_6 (hT : auxDef_12108 sc) {θ : ℝ≥0} (hθ : θ ≤ 1) {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_step_24580 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (h_step_463 : w.AuxNs3805 sc Q a) (h_step_6293 : w.AuxNs3805 sc Q fun m μ => a m μ - θ) (h_step_49256 : w.AuxNs3805 sc Q₂ a)
    {ζ : ZmodDistLogStruct2 w sc q a} {h_step_44586 : ZmodDistLogStruct2 w sc q fun m μ => a m μ - θ} (hζ : ZmodNnrealStruct ζ) (h_step_25168 : ZmodNnrealStruct h_step_44586)
    {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    integralNnrealFinsetDef sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) - aux_decl_302 sc 2 ≤
      aux_sym_6129 ((aux_sym_1960 θ ζ.toAuxStruct302).Y X) (h_step_44586.Y X) := by
  classical
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_40752 : 1 ≤ sc.Y := by linarith [sc.aux_le_lem_6323]
  set aux_sym_2733 : ℝ := sc.T ^ (1 / 2000 : ℝ) with h_step_44550
  have h_step_16038 : 1 ≤ aux_sym_2733 := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_38455 : aux_sym_2733 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_12593 : aux_sym_2733 ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_44550, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h_step_8739 : ∀ {c : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc Q c), integralNnrealFinsetDef sc.n c c ≤ aux_sym_2733 ^ 2 := by
    intro c J
    have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.aux_le_lem_5434⟩
    rw [h_step_12593]
    exact (log_le_of_measurable_nnreal_lem_2 J.aux_sym_3831.1 J.le_one h_step_40752 hs).trans hT.2.1
  have hga := h_step_8739 h_step_463
  have hgr := h_step_8739 h_step_6293
  have hle : Le (zmodDef_178 Q q) h_step_463.toAuxStruct96.toAuxStruct302 ζ.toAuxStruct302 (aux_decl_302 sc 1) :=
    of_log_lem_28 (fun m μ => le_refl (a m μ)) h_step_463 h_step_463 hQ₂ h_step_24580 h_step_49256 hζ hQ h_step_49029 hT
  have hy : ∀ X : aux_sym_1797 → ZMod q, AuxNs2909 X → aux_sym_2804 (ζ.toAuxStruct302.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X' hX'
    have h1 := (abs_le.mp (hζ.aux_sym_9005 X' hX')).2
    have hsq : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
    have h_step_12461 : aux_sym_2733 ^ 2 ≤ sc.T - 1 := by
      rw [h_step_12593]
      have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
        have h : (2 : ℝ) ^ (2 : ℝ) ≤ sc.T := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact le_trans (le_trans (by norm_num : ((2 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
        calc (2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
          _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
      nlinarith
    have hinv : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; exact aux_sym_9572
    have hn2 : aux_sym_2804 (ζ.toAuxStruct302.Y X') ^ 2 ≤ (sc.T ^ (1 / 2 : ℝ)) ^ 2 := by
      show aux_sym_2804 (ζ.Y X') ^ 2 ≤ _
      rw [hsq]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hn2
  have hip := le_of_zmod_log_lem_8 hT h_step_16038 h_step_38455 hga hgr (id : ZMod q → ZMod q)
    (by simpa using AuxNs207.aux_lem_18682 (Equiv.refl (ZMod q))) h_step_463 ζ.toAuxStruct302 hy hle hQ h_step_49029 h_step_6293 h_step_25168 hX
  obtain ⟨E, -, h_step_37732⟩ := aux_lem_9289 Unit hX.1
  obtain ⟨B, hB, -⟩ := AuxNs2909.aux_lem_17258 hX h_step_37732.symm
  have hfix : aux_sym_34 X (ζ.Y X) := ζ.fix X hX
  have hfr : aux_sym_34 X (h_step_44586.Y X) := h_step_44586.fix X hX
  have h_step_26491 : (aux_sym_1960 θ ζ.toAuxStruct302).Y X = aux_decl_921 X (ζ.Y X ⊞₂ θ • B.aux_sym_191 w.A.toAuxStruct53) := aux_eq_lem_11924 hB hfix θ
  have h_step_23906 := (dist_le_lem_121 (aux_lem_5172 X).1 (aux_lem_5172 X).2 (ζ.Y X ⊞₂ θ • B.aux_sym_191 w.A.toAuxStruct53)).2.2.1
    (h_step_44586.Y X) hfr
  have aux_sym_903 := aux_lem_27896 (h_step_44586.Y X) (ζ.Y X) (θ • B.aux_sym_191 w.A.toAuxStruct53)
  have aux_sym_4595 : aux_sym_6129 (h_step_44586.Y X) (θ • B.aux_sym_191 w.A.toAuxStruct53) = θ * aux_sym_6129 (h_step_44586.Y X) (B.aux_sym_191 w.A.toAuxStruct53) := by
    have h := aux_sym_3973 1 θ (h_step_44586.Y X) (B.aux_sym_191 w.A.toAuxStruct53)
    rw [one_smul, NNReal.coe_one, one_mul] at h
    exact h
  have h_step_23016 : B.aux_sym_7508 (h_step_44586.Y X) := hfr.on hB.ge
  have h_step_1592 := ((aux_sym_788.aux_sym_2786 (W := w.A.toAuxStruct53) B).aux_sym_6701 _).1 (aux_sym_788.aux_lem_21342 h_step_23016)
  rw [hB.top] at h_step_1592
  have h_step_10874 := (abs_le.mp (h_step_25168.zmod_fld_8 X hX)).2
  have hs : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(h_step_6293.supp m μ (by exact_mod_cast h)).1, lt_of_lt_of_le (h_step_6293.supp m μ (by exact_mod_cast h)).2 sc.aux_le_lem_5434⟩
  have hmeas : ∀ m, Measurable fun μ => ((a m μ - θ : ℝ≥0) : ℝ) := fun m =>
    measurable_coe_nnreal_real.comp (h_step_6293.aux_sym_3831.1 m)
  have h_step_22516 : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≤ 1 := fun m μ => by exact_mod_cast h_step_6293.le_one m μ
  have aux_sym_8526 := of_integrable_nnreal_lem sc.n a θ
    (fun m => integrable_of_measurable_lem_9 ((hmeas m).mul (hmeas m)) (fun μ => by positivity)
      (fun μ => by nlinarith [h_step_22516 m μ, NNReal.coe_nonneg (a m μ - θ)])
      (fun μ h => hs m μ (by rintro h'; exact h (by rw [h', zero_mul]))))
    (fun m => integrable_of_measurable_lem_9 (hmeas m) (fun μ => by positivity) (h_step_22516 m) (hs m))
  have h_step_37396 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_step_54337 : (0 : ℝ) ≤ θ := θ.2
  have h_step_41736 := aux_le_lem_5092 hT.1 (le_refl aux_sym_2733) h_step_54337 h_step_37396
  have h_step_14692 : (θ : ℝ) * aux_sym_6129 (h_step_44586.Y X) (aux_sym_9505 w.A.toAuxStruct53 X) ≤
      θ * integralNnrealFinsetDef_3 sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) h_step_54337
  have h_step_46573 : (θ : ℝ) * aux_sym_6129 (h_step_44586.Y X) (B.aux_sym_191 w.A.toAuxStruct53) =
      -((θ : ℝ) * aux_sym_6129 (h_step_44586.Y X) (aux_sym_9505 w.A.toAuxStruct53 X)) := by
    linear_combination (θ : ℝ) * h_step_1592
  have h_step_10869 : aux_sym_6129 (ζ.Y X ⊞₂ θ • B.aux_sym_191 w.A.toAuxStruct53) (h_step_44586.Y X) ≤
      aux_sym_6129 (aux_decl_921 X (ζ.Y X ⊞₂ θ • B.aux_sym_191 w.A.toAuxStruct53)) (h_step_44586.Y X) := h_step_23906
  have h_step_45571 : integralNnrealFinsetDef sc.n a (fun m μ => a m μ - θ) - aux_decl_302 sc 1 - 10 * aux_decl_302 sc 1 * aux_sym_2733 ≤
      aux_sym_6129 (ζ.Y X) (h_step_44586.Y X) := hip
  rw [h_step_26491]
  have hc1 : aux_sym_6129 (h_step_44586.Y X) (ζ.Y X) = aux_sym_6129 (ζ.Y X) (h_step_44586.Y X) := aux_sym_876 _ _
  have aux_sym_514 := aux_sym_876 (ζ.Y X ⊞₂ θ • B.aux_sym_191 w.A.toAuxStruct53) (h_step_44586.Y X)
  unfold aux_decl_302 at h_step_45571 ⊢
  linarith

end aux_sym_10207.aux_sym_7357.AuxNs1753
