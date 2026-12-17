module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodDistLe36
public import Proofs.Finset.LogFinsetCardNonempty
public import Proofs.Measure.MeasurableMeasureIntegrable119
public import Proofs.Measure.MeasurableMeasureIntegrable110
public import Proofs.Measure.MeasureZmodDistLe39

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem aux_le_lem_6211 {T g v s p : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hg : g ≤ T ^ (1 / 1000 : ℝ))
    (hs : |s ^ 2 - g| ≤ 1 / T) (aux_sym_10642 : 0 ≤ v)
    (aux_sym_6589 : v ≤ √g + √(2 / T + (T ^ (-((1 / 3 : ℝ) ^ 2))) ^ 2 / 50) + T ^ (-(1 / 20 : ℝ)))
    (hp : g - T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ p) :
    v ^ 2 + s ^ 2 - 2 * p ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
  have h_step_36398 : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_9170 : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h_step_36398 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear h_step_36398
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 2000 : ℝ) with hP
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  have aux_sym_9449 : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have he0 : 0 ≤ e := by positivity
  have het : e ≤ t := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have aux_sym_799 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have hinv : 1 / T ≤ t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_36891 : t ^ 2 ≤ t := by nlinarith
  have aux_sym_5102 : √(2 / T + e ^ 2 / 50) ≤ 2 * t := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : 2 / T = 2 * (1 / T) := by ring
    have aux_sym_5187 : e ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ he0 het 2
    nlinarith
  have hsg : √g ≤ P := by
    refine (Real.sqrt_le_sqrt hg).trans (le_of_eq ?_)
    rw [hP, Real.sqrt_eq_rpow, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have habs := abs_le.mp hs
  have h_step_47183 : 0 < 1 / T := one_div_pos.mpr aux_sym_4786
  have hgg : √g ^ 2 ≤ g + 1 / T := by
    by_cases aux_sym_6713 : 0 ≤ g
    · rw [Real.sq_sqrt aux_sym_6713]
      linarith
    · rw [Real.sqrt_eq_zero'.mpr (by linarith)]
      nlinarith [sq_nonneg s]
  have hv' : v ≤ √g + 3 * t := by linarith
  have h1 : v ^ 2 ≤ √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by
    calc v ^ 2 ≤ (√g + 3 * t) ^ 2 := pow_le_pow_left₀ aux_sym_10642 hv' 2
      _ = √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by ring
  have h2 : √g * t ≤ P * t := mul_le_mul_of_nonneg_right hsg aux_sym_9449
  have h3 : t ≤ P * t := le_mul_of_one_le_left aux_sym_9449 hP1
  have hsum : v ^ 2 + s ^ 2 - 2 * p ≤ 19 * (P * t) := by linarith
  have h_step_26073 : 0 ≤ P * t := by positivity
  have hfin : T ^ (1 / 100 : ℝ) * (P * t) ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
    rw [hP, ht, ← Real.rpow_add aux_sym_4786, ← Real.rpow_add aux_sym_4786, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  nlinarith

theorem log_nnreal_le_lem_50 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, auxDef_12108 sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.AuxNs3805 sc Q a) → Nonempty (w.AuxNs3805 sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.AuxNs3805 sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : ZmodDistLogStruct2 w sc q' (fun m μ => min (a m μ) θ), ZmodNnrealStruct ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.AuxNs3805 sc Q₂ a) → Nonempty (w.AuxNs3805 sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ h_step_2587 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), ZmodNnrealStruct h_step_2587) →
    ∀ {ζ : ZmodDistLogStruct2 w sc q a} {h_step_8617 : ZmodDistLogStruct2 w sc q fun m μ => min (a m μ) θ}
      {h_step_44586 : ZmodDistLogStruct2 w sc q fun m μ => a m μ - θ}, ZmodNnrealStruct ζ → ZmodNnrealStruct h_step_8617 → ZmodNnrealStruct h_step_44586 →
    aux_sym_7087 (aux_sym_1960 θ ζ.toAuxStruct302) h_step_44586.toAuxStruct302 (aux_decl_302 sc 4) := by
  obtain ⟨c, hc⟩ := AuxNs1753.zmod_log_le_lem_17
  refine ⟨c, ?_⟩
  rintro w sc q q' Q _ _ _ a θ hT hθ hdvd hq' hQ h_step_49029 ⟨aux_sym_2264⟩ ⟨aux_sym_10635⟩ ⟨h_step_14245⟩ hζ' Q₂ _ hQ₂ h_step_24580 ⟨h_step_33638⟩ ⟨h_step_54470⟩ ⟨aux_sym_1634⟩
    ⟨h_step_2587, h_step_23532⟩ ζ h_step_8617 h_step_44586 hζ h_step_30632 h_step_25168
  intro X hX
  have h_step_41736 := hc (b := fun m μ => min (a m μ) θ) hT hθ (fun m μ => min_le_right _ _) hdvd hq' hQ h_step_49029 hQ₂
    h_step_24580 ⟨aux_sym_10635⟩ ⟨h_step_54470⟩ hζ' h_step_30632 X hX
  have aux_sym_8976 := AuxNs1753.le_of_zmod_log_lem_6 hT hθ hQ h_step_49029 hQ₂ h_step_24580 aux_sym_2264 h_step_14245 h_step_33638 hζ h_step_25168 hX
  have h_step_42453 : aux_sym_7087 ζ.toAuxStruct302 h_step_8617.toAuxStruct302
      (√(nnrealDef_188 sc.n a fun m μ => min (a m μ) θ) + √(2 / sc.T + aux_decl_302 sc 2 ^ 2 / 50)) :=
    fun Y hY => dist_le_of_zmod_log_lem_15 hQ h_step_49029 hT aux_sym_2264 aux_sym_10635 aux_sym_1634 h_step_23532 hζ h_step_30632 hY
  rw [AuxNs1753.of_nnreal_lem_399 aux_sym_2264 θ] at h_step_42453
  have h_step_26491 := aux_sym_7087.aux_sym_1960 θ h_step_42453 X hX
  have aux_sym_6589 : aux_sym_2804 ((aux_sym_1960 θ ζ.toAuxStruct302).Y X) ≤ √(integralNnrealFinsetDef sc.n (fun m μ => a m μ - θ) fun m μ => a m μ - θ) +
      √(2 / sc.T + aux_decl_302 sc 2 ^ 2 / 50) + sc.T ^ (-(1 / 20 : ℝ)) := by
    have h_step_35581 : aux_sym_2804 ((aux_sym_1960 θ ζ.toAuxStruct302).Y X) ≤ dist ((aux_sym_1960 θ ζ.toAuxStruct302).Y X) ((aux_sym_1960 θ h_step_8617.toAuxStruct302).Y X) +
        aux_sym_2804 ((aux_sym_1960 θ h_step_8617.toAuxStruct302).Y X) := dist_triangle _ _ _
    linarith
  have hg : integralNnrealFinsetDef sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_step_40752 : 1 ≤ sc.Y := by linarith [sc.aux_le_lem_6323]
    have hs : ∀ m μ, (fun m μ => a m μ - θ) m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(h_step_14245.supp m μ h).1, lt_of_lt_of_le (h_step_14245.supp m μ h).2 sc.aux_le_lem_5434⟩
    exact (log_le_of_measurable_nnreal_lem_2 h_step_14245.aux_sym_3831.1 h_step_14245.le_one h_step_40752 hs).trans hT.2.1
  have hsq := aux_le_lem_6211 hT.1 hg (h_step_25168.aux_sym_9005 X hX) (aux_sym_6881 _) aux_sym_6589 aux_sym_8976
  have hd : dist ((aux_sym_1960 θ ζ.toAuxStruct302).Y X) (h_step_44586.Y X) ^ 2 ≤ aux_decl_302 sc 4 ^ 2 := by
    rw [dist_lem]
    exact hsq
  have aux_sym_6653 := dist_nonneg (x := (aux_sym_1960 θ ζ.toAuxStruct302).Y X) (y := h_step_44586.Y X)
  have he0 : 0 ≤ aux_decl_302 sc 4 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  nlinarith

end aux_sym_10207.aux_sym_7357
