module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureIntegrableZmodLe
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Measure.MeasurableMeasureIntegrableEq43

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs3855

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem of_nnreal_lem_199 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    integralNnrealFinsetDef n (fun m μ => min (a m μ) θ) (fun m μ => a m μ - θ) =
      θ * integralNnrealFinsetDef_3 n (fun m μ => a m μ - θ) := by
  unfold integralNnrealFinsetDef integralNnrealFinsetDef_3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext μ
  dsimp only
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h]
    simp
  · rw [min_eq_right h]
    ring

private theorem eq_of_nnreal_lem_180 (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
  funext m μ
  simp only [Pi.add_apply]
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h, min_eq_left h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem le_of_zmod_log_lem_3 {Q : ℕ} [NeZero Q] {a b c : ℕ → ℝ → ℝ≥0} (habc : a + b = c)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : auxDef_12108 sc)
    (aux_sym_2264 : w.AuxNs3805 sc Q a) (aux_sym_10635 : w.AuxNs3805 sc Q b) (aux_sym_1681 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • c))
    {h_step_38300 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • c)} (h_step_42071 : ZmodNnrealStruct h_step_38300) {ζ : ZmodDistLogStruct2 w sc q a} {ζ' : ZmodDistLogStruct2 w sc q b}
    (hζ : ZmodNnrealStruct ζ) (hζ' : ZmodNnrealStruct ζ') {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    |aux_sym_6129 (ζ.Y X) (ζ'.Y X) - integralNnrealFinsetDef sc.n a b| ≤ aux_decl_302 sc 2 ^ 2 / 100 := by
  subst habc
  exact aux_sym_10207.aux_sym_7357.le_of_zmod_log_lem_10 hQ h_step_49029 hT aux_sym_2264 aux_sym_10635 aux_sym_1681 h_step_42071 hζ hζ' hX

private theorem aux_le_lem_6633 (hT : auxDef_12108 sc) :
    6 * (1 / sc.T) + aux_decl_302 sc 2 ^ 2 / 50 ≤ sc.T ^ (1 / 100 : ℝ) * aux_decl_302 sc 2 := by
  have aux_sym_8951 : (10 : ℝ) ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  norm_num at aux_sym_8951
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) aux_sym_8951
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  set x := sc.T ^ (1 / 9 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos aux_sym_4786 _
  have aux_sym_3111 : x ^ 9 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have hE : aux_decl_302 sc 2 = x⁻¹ := by
    unfold aux_decl_302
    rw [hx, ← Real.rpow_neg aux_sym_4786.le]
    norm_num
  have hx2 : 2 ≤ x := by
    by_contra h
    push Not at h
    have h_step_256 := pow_lt_pow_left₀ h hx0.le (by norm_num : (9 : ℕ) ≠ 0)
    rw [aux_sym_3111] at h_step_256
    norm_num at h_step_256
    linarith
  have h_step_21241 : (256 : ℝ) ≤ x ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hx2 8
    norm_num at this
    linarith
  have h_step_2030 : 100 * x ≤ x ^ 9 := by
    have : x ^ 9 = x * x ^ 8 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h_step_21241 hx0.le]
  have h_step_17829 : 1 / sc.T ≤ x⁻¹ / 100 := by
    rw [← aux_sym_3111, div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, one_mul,
      le_div_iff₀ hx0]
    linarith
  have aux_sym_4735 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_step_4308 : 0 ≤ x⁻¹ := inv_nonneg.2 hx0.le
  have hsq : x⁻¹ ^ 2 ≤ x⁻¹ := by nlinarith
  have h_step_40367 : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  rw [hE]
  nlinarith

theorem zmod_dist_le_of_log_lem_5 (hθ : sc.T⁻¹ ≤ θ) (h_step_37396 : θ ≤ 1) (hT : auxDef_12108 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (h_step_463 : w.AuxNs3805 sc Q a) (h_step_1093 : w.AuxNs3805 sc Q (fun m μ => min (a m μ) θ)) (h_step_6293 : w.AuxNs3805 sc Q (fun m μ => a m μ - θ))
    (h_step_16447 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • a)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (h_step_24580 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_14937 : w.AuxNs3805 sc Q₂ (fun m μ => min (a m μ) θ))
    {h_step_49150 : ZmodDistLogStruct2 w sc q (fun m μ => min (a m μ) θ)} {h_step_33576 : ZmodDistLogStruct2 w sc q (fun m μ => a m μ - θ)} {h_step_44586 : ZmodDistLogStruct2 w sc q' (fun m μ => a m μ - θ)}
    {h_step_39718 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • a)} (h_step_6966 : ZmodNnrealStruct h_step_49150) (h_step_38405 : ZmodNnrealStruct h_step_33576) (h_step_25168 : ZmodNnrealStruct h_step_44586)
    (h_step_22581 : ZmodNnrealStruct h_step_39718) {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (h_step_49150.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X') (h_step_33576.Y (fun o => Z o + ((X' o).val : ZMod q))) ^ 2 ≤
      dist (h_step_49150.Y Z ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X') (h_step_44586.Y X') ^ 2 + sc.T ^ (1 / 100 : ℝ) * aux_decl_302 sc 2 := by
  set W := w.A.toAuxStruct53 with hW
  set D : aux_sym_1797 → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have aux_sym_5944 : AuxNs2909 Z := aux_sym_1069.aux_sym_9113 h_step_24688
  have hX' : AuxNs2909 X' := aux_sym_1069.aux_sym_10511 h_step_24688
  have h_step_26322 : Indep Z X' := ((aux_sym_3104).1 h_step_24688).2.2
  have h_step_45126 := Indep.aux_sym_4519 aux_sym_5944 h_step_26322 fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)
  have h_step_36136 : AuxNs2909 D := h_step_45126.1
  have hDX : Indep D X' := h_step_45126.2
  have aux_sym_5389 : aux_sym_34 X' (θ • aux_sym_9505 W X') := AuxNs5947.of_nnreal_lem_478 (aux_sym_9660 hX'.1) θ
  have h_step_52259 : aux_sym_34 D (h_step_49150.Y D) := h_step_49150.fix D h_step_36136
  have h_step_23531 : aux_sym_34 D (h_step_33576.Y D) := h_step_33576.fix D h_step_36136
  have h_step_33483 : aux_sym_34 Z (h_step_49150.Y Z) := h_step_49150.fix Z aux_sym_5944
  have h_step_1893 : aux_sym_34 X' (h_step_44586.Y X') := h_step_44586.fix X' hX'
  have nN : ∀ y : w.A.M.F, y.aux_sym_181 = 0 → AuxNs3846 y := fun y h => aux_lem_17726 h
  have h_step_23979 := h_step_49150.mean D h_step_36136
  have h_step_11097 := h_step_33576.mean D h_step_36136
  have h_step_54279 := h_step_49150.mean Z aux_sym_5944
  have h_step_37151 := nN _ h_step_23979
  have aux_sym_10845 := nN _ h_step_11097
  have h_step_15642 := nN _ h_step_54279
  have i0 : AuxNs3846 (0 : w.A.M.F) := nN _ (by rw [aux_sym_6440.aux_sym_8397])
  have h_step_16229 : AuxNs3846 (h_step_49150.Y D ⊞₂ h_step_33576.Y D) := nN _ (by rw [aux_sym_6440.aux_eq_lem_2289, h_step_23979, h_step_11097]; ring)
  have h_step_23485 : AuxNs3846 (h_step_49150.Y D ⊞₂ 0) := by rw [aux_sym_4274]; exact h_step_37151
  have h_step_19608 : AuxNs3846 (h_step_49150.Y Z ⊞₂ 0) := by rw [aux_sym_4274]; exact h_step_15642
  have aux_sym_10678 := (dist_eq_lem_155 (W := W) hDX h_step_37151 aux_sym_10845 h_step_16229 h_step_52259 h_step_23531 aux_sym_5389 (AuxNs423.aux_sym_10174 X')).2.1
  have N2 := (dist_eq_lem_155 (W := W) hDX h_step_37151 i0 h_step_23485 h_step_52259 (AuxNs423.aux_sym_10174 D) (AuxNs423.aux_sym_10174 X') aux_sym_5389).2.1
  have aux_sym_5246 := (dist_eq_lem_155 (W := W) h_step_26322 h_step_15642 i0 h_step_19608 h_step_33483 (AuxNs423.aux_sym_10174 Z) aux_sym_5389 h_step_1893).2.1
  have aux_sym_7669 := (dist_eq_lem_155 (W := W) h_step_26322 h_step_15642 i0 h_step_19608 h_step_33483 (AuxNs423.aux_sym_10174 Z) (AuxNs423.aux_sym_10174 X') aux_sym_5389).2.1
  simp only [aux_sym_4274, aux_sym_3680, aux_eq_zero_lem_1076, aux_eq_zero_lem_235, add_zero, zero_add] at aux_sym_10678 N2 aux_sym_5246 aux_sym_7669
  have aux_sym_3655 := h_step_6966.aux_sym_9005 D h_step_36136
  have h_step_2289 := h_step_6966.aux_sym_9005 Z aux_sym_5944
  have h_step_50124 := h_step_38405.aux_sym_9005 D h_step_36136
  have h_step_23507 := h_step_25168.aux_sym_9005 X' hX'
  have hpa := h_step_25168.zmod_fld_8 X' hX'
  have h_step_37784 := le_of_zmod_log_lem_3 (eq_of_nnreal_lem_180 a θ) hQ h_step_49029 hT h_step_1093 h_step_6293 h_step_16447 h_step_22581 h_step_6966 h_step_38405 h_step_36136
  have hg := of_nnreal_lem_199 sc.n a θ
  have h_step_38071 : aux_sym_6129 (θ • aux_sym_9505 W X') (h_step_44586.Y X') = θ * aux_sym_6129 (h_step_44586.Y X') (aux_sym_9505 W X') := by
    rw [aux_sym_1725, aux_sym_876 (aux_sym_9505 W X')]
  have du := dist_lem (h_step_49150.Y D ⊞₂ θ • aux_sym_9505 W X') (h_step_33576.Y D)
  have h_step_3897 := dist_lem (h_step_49150.Y Z ⊞₂ θ • aux_sym_9505 W X') (h_step_44586.Y X')
  have nu := aux_eq_lem_15214 (h_step_49150.Y D) (θ • aux_sym_9505 W X')
  have aux_sym_3087 := aux_eq_lem_15214 (h_step_49150.Y Z) (θ • aux_sym_9505 W X')
  have hs := aux_le_lem_6633 hT
  have h_step_19380 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_step_37396
  have h_step_54337 : (0 : ℝ) ≤ θ := θ.2
  rw [abs_le] at aux_sym_3655 h_step_2289 h_step_50124 h_step_23507 hpa h_step_37784
  have aux_sym_9572 : (0 : ℝ) ≤ 1 / sc.T := by
    have : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
    positivity
  have h_step_24697 : (θ : ℝ) * (1 / sc.T) ≤ 1 / sc.T := mul_le_of_le_one_left aux_sym_9572 h_step_19380
  have h_step_38939 : (θ : ℝ) * aux_sym_6129 (h_step_44586.Y X') (aux_sym_9505 W X') ≤
      θ * integralNnrealFinsetDef_3 sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hpa.2]) h_step_54337
  rw [du, h_step_3897, nu, aux_sym_3087, aux_sym_10678, aux_sym_5246, N2, aux_sym_7669, h_step_38071]
  rw [hg] at h_step_37784
  linarith only [aux_sym_3655.1, aux_sym_3655.2, h_step_2289.1, h_step_2289.2, h_step_50124.1, h_step_50124.2, h_step_23507.1, h_step_23507.2, h_step_37784.1, h_step_37784.2, h_step_38939, h_step_24697, hs, aux_sym_9572]

end aux_sym_10207.aux_sym_7357.AuxNs3855
