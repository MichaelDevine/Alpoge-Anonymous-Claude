module
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureDistExpLe2
import Proofs.Measure.MeasureDistLogLe9
import Proofs.Measure.MeasureFilterDistLe24
import Proofs.Metric.DistSqrtNnrealLe
import Proofs.Metric.DistNnrealEq8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207.AuxNs1723

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

structure AuxNs1240 (S S₁ δ : ℝ) : Prop where
  fld_2679 : 10 ^ 9 ≤ S₁
  fld_780 : S₁ ^ 8 ≤ S
  fld_1423 : 1 / (4 * S₁) ≤ δ
  fld_2776 : δ ≤ 1
  aux_sym_7314 : ∃ ω : AuxNs26, S ^ 140 ≤ ω.Λ

namespace AuxNs1240

variable {S S₁ δ : ℝ}

theorem aux_le_lem_8229 (hr : AuxNs1240 S S₁ δ) : S₁ ^ 5 ≤ S := by
  have h1 : (1 : ℝ) ≤ S₁ := by linarith [hr.fld_2679]
  exact le_trans (pow_le_pow_right₀ h1 (by norm_num)) hr.fld_780

theorem aux_decl_217 (hr : AuxNs1240 S S₁ δ) :
    1 ≤ S₁ ∧ 8 * S₁ ≤ S ∧ 100 ≤ S ∧ 0 < δ ∧ 1 / S ≤ δ ∧ 1 ≤ Real.log S ∧ 1 ≤ 4 * S₁ * δ := by
  have hS₁ := hr.fld_2679
  have h1 : (1 : ℝ) ≤ S₁ := by linarith
  have h5 := hr.aux_le_lem_8229
  have h4 : 8 * S₁ ≤ S₁ ^ 5 := by
    have : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ ^ 1 := (pow_one S₁).symm
        _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have hS : 8 * S₁ ≤ S := h4.trans h5
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hr.fld_1423
  refine ⟨h1, hS, by linarith, aux_sym_6035, ?_, ?_, ?_⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity) (by linarith : 4 * S₁ ≤ S)) hr.fld_1423
  · rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  · have h := hr.fld_1423
    rw [div_le_iff₀ (by positivity)] at h
    linarith

theorem aux_sym_1586 (hr : AuxNs1240 S S₁ δ) : 4 * S₁ ^ 6 * Real.log S ≤ S / 2 := by
  obtain ⟨h1, -, hS, -, -, -, -⟩ := hr.aux_decl_217
  have hS₁ := hr.fld_2679
  have h_step_21241 := hr.fld_780
  have hp : 0 < S₁ ^ 8 := by positivity
  have aux_sym_5417 : Real.log S ≤ 8 * S₁ + S / S₁ ^ 8 := by
    have e : S = S₁ ^ 8 * (S / S₁ ^ 8) := by field_simp
    have ht : 0 < S / S₁ ^ 8 := by positivity
    rw [e, Real.log_mul hp.ne' ht.ne', Real.log_pow, ← e]
    have := Real.log_le_sub_one_of_pos (show 0 < S₁ by linarith)
    have := Real.log_le_sub_one_of_pos ht
    push_cast
    linarith
  have e2 : S₁ ^ 6 * (S / S₁ ^ 8) = S / S₁ ^ 2 := by field_simp
  have aux_sym_10106 : 0 ≤ S₁ ^ 6 := by positivity
  have hA : S₁ ^ 6 * Real.log S ≤ 8 * S₁ ^ 7 + S / S₁ ^ 2 := by
    have := mul_le_mul_of_nonneg_left aux_sym_5417 aux_sym_10106
    rw [mul_add, e2] at this
    nlinarith
  have hB : 128 * S₁ ^ 7 ≤ S₁ ^ 8 := by
    have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 7)
    calc 128 * S₁ ^ 7 ≤ S₁ * S₁ ^ 7 := this
      _ = S₁ ^ 8 := by ring
  have hC : 16 * (S / S₁ ^ 2) ≤ S := by
    rw [div_eq_mul_inv]
    have hi : S₁⁻¹ ^ 2 ≤ 1 / 16 := by
      rw [inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have : 16 * (S * (S₁ ^ 2)⁻¹) = S * (16 * (S₁ ^ 2)⁻¹) := by ring
    rw [this, ← inv_pow]
    nlinarith
  nlinarith

end AuxNs1240

theorem log_of_nnreal_lem_2 {S S₁ δ : ℝ} (hr : AuxNs1240 S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.aux_sym_49 x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {Θ : Type} {Z : aux_sym_1797 → Θ} (aux_sym_5944 : Loc Z) {σ : ℝ}
    (hσ : 1 ≤ σ) (h_step_13932 : σ ≤ S₁) (hH : H Z ≤ σ ^ 2) {η : ℝ} (hη : 1 / S ≤ η) (h_step_21851 : η ≤ 1) :
    w.aux_sym_49 (x ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 Z) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.aux_sym_7314
  obtain ⟨h1, h_step_17716, hS, aux_sym_6035, hinv, aux_sym_2961, h_step_42263⟩ := hr.aux_decl_217
  have hS₁ := hr.fld_2679
  have h5 := hr.aux_le_lem_8229
  have hδ1 := hr.fld_2776
  obtain ⟨s, hs, aux_sym_4289, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 aux_sym_5944 hσ aux_sym_6035 hδ1 hH
  have h_step_22640 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_step_40232 : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ aux_sym_6035]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) aux_sym_6035)).trans (by linarith)
  have h_step_10028 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ aux_sym_6035]; linarith)
  set aux_sym_5292 := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have h_step_22905 : 0 ≤ aux_sym_5292 := by positivity
  have h_step_55384 : aux_sym_5292 ≤ 100 * S₁ ^ 3 := by
    have : aux_sym_5292 ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have h_step_50133 : ρ * aux_sym_5292 ≤ 100 * S₁ ^ 4 := by
    calc ρ * aux_sym_5292 ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ h_step_55384 h_step_22905 (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have h_step_42846 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have aux_sym_2784 : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have h_step_46660 : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := dist_log_le_lem_26 w.aux_sym_8186 ω hS hη h_step_21851 (by linarith) (by linarith) (by linarith)
    (by linarith) h_step_46660 hr' (IsRat.smul w.aux_sym_8186 hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * aux_sym_5292 = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have h_step_14704 : 0 ≤ Real.log S := by linarith
    have h_step_24143 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have h_step_43846 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * aux_sym_5292 + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul h_step_43846 aux_sym_2961 (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * aux_sym_5292 + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) h_step_14704
    nlinarith
  · show dist u (x ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 Z) ≤ o + ρ * δ + η
    have e1 := aux_sym_10020.dist_lem_19 r (ρ • s) x (ρ • aux_sym_9505 w.A.toAuxStruct53 Z)
    rw [aux_sym_10020.dist_eq_of_nnreal_lem] at e1
    have e2 := mul_le_mul_of_nonneg_left aux_sym_4289 h_step_22640
    have aux_sym_7858 := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 Z)
    nlinarith

theorem log_lem_72 {S S₁ δ : ℝ} (hr : AuxNs1240 S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.aux_sym_49 x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S) {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η)
    (h_step_21851 : η ≤ 1) :
    w.aux_sym_49 (aux_decl_921 Z x) (R + η) (D + 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S) (o + 2 * η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.aux_sym_7314
  obtain ⟨h1, h_step_17716, hS, -, -, aux_sym_2961, -⟩ := hr.aux_decl_217
  have h_step_25833 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have h_step_42332 : 1 ≤ 8 * S₁ * η := by
    have h := hη
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hinv : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) h_step_17716) hη
  have hS₁ := hr.fld_2679
  have h5 := hr.aux_le_lem_8229
  set a : ℝ := 2 * S₁ / η with ha
  have ha0 : 0 ≤ a := by positivity
  have haS : a ≤ 16 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ h_step_25833]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have aux_sym_6804 : 0 < N := Nat.succ_pos _
  have h_step_55367 : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have h_step_41110 : (N : ℝ) ≤ 256 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have e1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have e2 : a ^ 2 ≤ (16 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have h_step_24143 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
  have h_step_5302 : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have h_step_40113 : 300 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (300 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 300 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have h_step_44574 : (N : ℝ) ≤ S := by linarith
  obtain ⟨u, hu, hud, -⟩ := dist_log_le_lem_48 w.aux_sym_8186 ω hS hinv h_step_21851 (by linarith) hD aux_sym_5944 hr' aux_sym_6804 h_step_44574
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h_step_55367
  have h_step_27875 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast aux_sym_6804)
  have h_step_14396 : a * η = 2 * S₁ := by rw [ha]; field_simp
  have h_step_23906 : 2 * R / Real.sqrt N ≤ η := by
    rw [div_le_iff₀ h_step_27875]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have h_step_14704 : 0 ≤ Real.log S := by linarith
    have h_step_42370 : (N : ℝ) * (R + 1) ≤ (256 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with     h0 | h0
      · exact mul_le_mul h_step_41110 (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0     := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (256 * S₁ ^ 4 + 2)    * (S₁ + 1) := by positivity
        linarith
    have e1 : (256 * S₁ ^ 4 + 2) * (S₁   + 1) ≤ 260 * S₁ ^ 5 := by nlinarith
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_step_42370.trans e1)
      (by norm_num : (0 : ℝ) ≤ 4 * 10    ^ 5)) h_step_14704
    nlinarith
  · have e1 := AuxNs57.dist_le_lem_256 Z r x
    have e2 := dist_triangle u (aux_decl_921 Z r) (aux_decl_921 Z x)
    linarith

end aux_sym_10207.AuxNs207.AuxNs1723
