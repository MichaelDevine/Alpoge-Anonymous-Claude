module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Measure.MeasureDistExpLe6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem log_le_lem_134 {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (a : ℝ) (k : ℕ), 0 < a ∧ 1 ≤ k ∧ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k ≤ (δ / 2) ^ 2 ∧
      a + 1 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
  obtain ⟨L, h_step_30822⟩ : ∃ L, L = Real.log (σ / δ) := ⟨_, rfl⟩
  obtain ⟨k, aux_sym_5302⟩ : ∃ k : ℕ, k = ⌈2 * L⌉₊ + 20 := ⟨_, rfl⟩
  obtain ⟨a, aux_sym_5150⟩ : ∃ a : ℝ, a = Real.exp 1 * σ * Real.sqrt (2 * k) := ⟨_, rfl⟩
  refine ⟨a, k, ?_⟩
  rw [← h_step_30822]
  have h_step_41279 : 0 < σ := by linarith
  have aux_sym_799 : 1 ≤ σ / δ := by rw [le_div_iff₀ hδ]; linarith
  have h_step_14704 : 0 ≤ L := h_step_30822 ▸ Real.log_nonneg aux_sym_799
  have h_step_13604 : Real.exp L = σ / δ := h_step_30822 ▸ Real.exp_log (by positivity)
  have aux_sym_6640 : 1 ≤ k := by omega
  have h_step_22207 : 2 * L + 20 ≤ (k : ℝ) := by
    have := Nat.le_ceil (2 * L)
    rw [aux_sym_5302]; push_cast; linarith
  have h_step_30725 : (k : ℝ) ≤ 2 * L + 21 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * L)
    rw [aux_sym_5302]; push_cast; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast aux_sym_6640
  have ha0 : 0 < a := by rw [aux_sym_5150]; positivity
  have aux_sym_2090 : a ^ 2 = Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) := by
    rw [aux_sym_5150, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨ha0, aux_sym_6640, ?_, ?_⟩
  · have hr : 2 * k * σ ^ 2 / a ^ 2 = (Real.exp 1 ^ 2)⁻¹ := by
      rw [aux_sym_2090]; field_simp
    rw [hr, inv_pow, ← pow_mul]
    have hE : Real.exp 1 ^ (2 * k) = Real.exp (2 * k) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hE, aux_sym_2090]
    have h_step_36067 : 2 * L + 1 ≤ (σ / δ) ^ 2 := by
      have := Real.add_one_le_exp (2 * L)
      rw [show 2 * L = L + L by ring, Real.exp_add, h_step_13604] at this
      nlinarith
    have aux_sym_7550 : (k : ℝ) ≤ 21 * (σ / δ) ^ 2 := by nlinarith
    have h_step_46922 : (σ / δ) ^ 4 * Real.exp 40 ≤ Real.exp (2 * k) := by
      have h1 : Real.exp (4 * L + 40) ≤ Real.exp (2 * k) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (4 * L + 40) = (σ / δ) ^ 4 * Real.exp 40 := by
        rw [Real.exp_add, show 4 * L = L + L + L + L by ring, Real.exp_add, Real.exp_add, Real.exp_add, h_step_13604]
        ring
      linarith
    have h_step_53984 : (168 : ℝ) ≤ Real.exp 38 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 38 by norm_num)
      nlinarith
    have h_step_31637 : 168 * Real.exp 1 ^ 2 ≤ Real.exp 40 := by
      have : Real.exp 40 = Real.exp 1 ^ 2 * Real.exp 38 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
    have hpos : 0 < Real.exp (2 * (k : ℝ)) := Real.exp_pos _
    have h_step_40232 : σ = δ * (σ / δ) := by field_simp
    rw [show Real.exp 1 ^ 2 * σ ^ 2 * (2 * (k : ℝ)) * (Real.exp (2 * k))⁻¹ =
      Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) / Real.exp (2 * k) by ring, div_le_iff₀ hpos]
    set t := σ / δ with ht
    have aux_sym_9449 : 0 < t := by positivity
    have h_step_44830 : σ ^ 2 = δ ^ 2 * t ^ 2 := by rw [h_step_40232]; ring
    rw [h_step_44830]
    have aux_sym_2947 : 0 ≤ Real.exp 1 ^ 2 := by positivity
    calc Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * k)
        ≤ Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * (21 * t ^ 2)) := by gcongr
      _ = δ ^ 2 * t ^ 4 * (168 * Real.exp 1 ^ 2) / 4 := by ring
      _ ≤ δ ^ 2 * t ^ 4 * Real.exp 40 / 4 := by gcongr
      _ = (δ / 2) ^ 2 * (t ^ 4 * Real.exp 40) := by ring
      _ ≤ (δ / 2) ^ 2 * Real.exp (2 * k) := by gcongr
  · have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hsq : Real.sqrt (2 * k) ≤ (19 / Real.exp 1) * (1 + L) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
      have aux_sym_5187 : Real.exp 1 ^ 2 ≤ 7.39 := by nlinarith
      have h1 : 2 * (k : ℝ) * Real.exp 1 ^ 2 ≤ 2 * (2 * L + 21) * 7.39 := by gcongr
      nlinarith [sq_nonneg L]
    have : a ≤ 19 * σ * (1 + L) := by
      rw [aux_sym_5150]
      calc Real.exp 1 * σ * Real.sqrt (2 * k) ≤ Real.exp 1 * σ * ((19 / Real.exp 1) * (1 + L)) := by gcongr
        _ = 19 * σ * (1 + L) := by field_simp
    have : 1 ≤ σ * (1 + L) := by nlinarith
    linarith


theorem dist_log_le_lem_31 (w : AuxNs1686 L) {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hn : aux_sym_2804 (w.W.F x) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.aux_sym_9065 * (σ + 1)) ∧ dist y (w.W.F x) ≤ δ ∧
      ∀ P ∈ w.aux_sym_5458, dist (w.aux_sym_27 P y) ((w.A.res P).F x) ≤ δ := by
  obtain ⟨a, k, ha0, aux_sym_6640, aux_sym_446, hra⟩ := log_le_lem_134 hσ hδ hδ₁
  have h_step_35407 : 0 ≤ w.aux_sym_9065 := by have := w.fld_2853.hundred; linarith
  have hm : aux_sym_127 (w.W.M.Sub Unit) = 1 := w.W.mass
  have h_step_47938 : (w.W.F x).aux_sym_181 = 0 := AuxNs3846.aux_sym_181 (aux_lem_3602 hx)
  have h_step_9775 : 0 < δ / 3 := by positivity
  set a' : ℝ≥0 := ⟨a, ha0.le⟩ with ha'
  have h_step_6274 : (a' : ℝ) = a := rfl
  have h_step_51665 : 0 < a' := by rw [← NNReal.coe_pos, h_step_6274]; exact ha0
  obtain ⟨hfin, hD⟩ := w.fld_2853.aux_sym_8746 x (δ / 3) 0 h_step_9775 a' hx
  set z := ((w.W.F x).aux_decl_82 (δ / 3) 0 h_step_9775).aux_decl_133 a' with hz
  have hR : aux_sym_740 z (a' : ℝ) := of_nnreal_lem_88 a' _
  have aux_sym_8683 := aux_sym_9833.Field.Ext.IsRat.aux_sym_2728 hfin hR
  have h_step_23054 : dist (w.W.F x) ((w.W.F x).aux_decl_133 a') ≤ δ / 2 := by
    have h := AuxNs3858.dist_of_nnreal_lem_2 (aux_lem_14043 hx) hn h_step_51665 aux_sym_6640
    rw [h_step_6274] at h
    have h2 : dist (w.W.F x) ((w.W.F x).aux_decl_133 a') ^ 2 ≤ (δ / 2) ^ 2 := le_trans h aux_sym_446
    nlinarith [dist_nonneg (x := w.W.F x) (y := (w.W.F x).aux_decl_133 a')]
  have h_step_43166 : dist ((w.W.F x).aux_decl_82 (δ / 3) 0 h_step_9775) (w.W.F x) ≤ δ / 3 := by
    rw [dist_comm]
    have := aux_sym_6440.dist_le_lem_299 (θ := 0) h_step_9775 (w.W.F x)
    rwa [hm, Real.sqrt_one, mul_one] at this
  have hzx : dist z (w.W.F x) ≤ 5 * δ / 6 := by
    have h1 : dist z ((w.W.F x).aux_decl_133 a') ≤ δ / 3 := by
      have := (aux_sym_6440.of_nnreal_lem_366 a').dist_le_mul ((w.W.F x).aux_decl_82 (δ / 3) 0 h_step_9775) (w.W.F x)
      simp only [NNReal.coe_one, one_mul] at this
      exact this.trans h_step_43166
    have h2 := dist_triangle z ((w.W.F x).aux_decl_133 a') (w.W.F x)
    rw [dist_comm ((w.W.F x).aux_decl_133 a')] at h2
    linarith
  obtain ⟨hc1, aux_sym_514⟩ := aux_sym_1256.dist_le_lem_184 hm z h_step_47938
  have hyx : dist z.aux_sym_2728 (w.W.F x) ≤ δ := by linarith
  refine ⟨z.aux_sym_2728, aux_sym_8683.mono ?_ ?_, hyx, fun P hP => ?_⟩
  · rw [h_step_6274]; linarith
  · have : aux_sym_2804 (w.W.F x) + δ / 3 ≤ σ + 1 := by linarith
    exact hD.trans (mul_le_mul_of_nonneg_left this  h_step_35407)
  · have h1 : w.aux_sym_27 P z.aux_sym_2728 = w.toAuxStruct6.auxDef_6224 (w.auxDef_7721 P hP) z.aux_sym_2728 := by
      rw [AuxNs1686.aux_sym_27, dif_pos hP] <;> rfl
    have h2 : w.toAuxStruct6.auxDef_6224 (w.auxDef_7721 P hP) (w.W.F x) = (w.A.res P).F x :=
      aux_sym_9833.Field.AuxStruct6.aux_eq_lem_9831 w.toAuxStruct6 (w.auxDef_7721 P hP) x hx
    rw [h1, ← h2]
    exact (aux_sym_9833.Field.AuxStruct6.aux_lem_20003 w.toAuxStruct6 _ _ _).trans hyx

theorem dist_log_le_lem_12 (w : AuxNs1686 L) {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : aux_sym_4249.aux_sym_1256.H Z ≤ σ ^ 2) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.aux_sym_9065 * (σ + 1)) ∧ dist y (aux_sym_9505 w.W Z) ≤ δ ∧
      ∀ P ∈ w.aux_sym_5458, dist (w.aux_sym_27 P y) (aux_sym_9505 (w.A.res P) Z) ≤ δ := by
  have hn : aux_sym_2804 (aux_sym_9505 w.W Z) ≤ σ := by
    have h2 : aux_sym_2804 (aux_sym_9505 w.W Z) ^ 2 ≤ σ ^ 2 := by rw [aux_eq_lem_12804 aux_sym_5944]; exact hH
    have h3 := sq_le_sq.mp h2
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ)] at h3
    exact (le_abs_self _).trans h3
  exact dist_log_le_lem_31 w (aux_lem_15041 aux_sym_5944) hσ hδ hδ₁ hn

theorem dist_log_le_of_finset_lem_3 (w : AuxNs1686 L) (I : Finset aux_sym_247) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hn : aux_sym_2804 (finsetDef_215 w.W I) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.aux_sym_9065 * (σ + 1)) ∧ dist y (finsetDef_215 w.W I) ≤ δ ∧
      ∀ P ∈ w.aux_sym_5458, dist (w.aux_sym_27 P y) (finsetDef_215 (w.A.res P) I) ≤ δ := by
  exact dist_log_le_lem_31 w (of_finset_lem_193 I) hσ hδ hδ₁ hn

end aux_sym_9833.Field.AuxNs305
