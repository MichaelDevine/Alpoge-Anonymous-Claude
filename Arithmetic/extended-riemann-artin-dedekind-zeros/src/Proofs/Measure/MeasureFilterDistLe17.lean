module
public import Proofs.Measure.MeasureFilterDistLe20
public import Proofs.Measure.MeasureFilterLogLe7
public import Proofs.Measure.MeasureZmodLog14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909.MeasureFilterNs25

open aux_sym_10207.Filter
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem aux_le_lem_5744 {a T : ℝ} (ha : 0 ≤ a) (h : a ^ 1000 ≤ T) : a ≤ T ^ (1 / 1000 : ℝ) := by
  calc a = (a ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

theorem aux_le_lem_7296 (sc : AuxStruct286) (hT : 62500 ≤ sc.T) : 250 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 6 := by
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hs : (250 : ℝ) ≤ Real.sqrt sc.T := by
    have := Real.abs_le_sqrt (show (250 : ℝ) ^ 2 ≤ sc.T by norm_num; linarith)
    rwa [abs_of_pos (by norm_num)] at this
  have aux_sym_2720 : 0 < Real.sqrt sc.T := by linarith
  have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ aux_sym_7357.aux_decl_302 sc 6 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : 250 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg aux_sym_4786.le, ← Real.sqrt_eq_rpow, div_le_iff₀ aux_sym_4786]
    have h_step_53037 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt aux_sym_4786.le
    calc (250 : ℝ) ≤ Real.sqrt sc.T := hs
      _ = (Real.sqrt sc.T)⁻¹ * sc.T := by
        rw [eq_inv_mul_iff_mul_eq₀ aux_sym_2720.ne']; exact h_step_53037
  exact h2.trans h1

theorem aux_le_lem_7724 (sc : AuxStruct286) (hT : 100 ≤ sc.T) : 2 * (sc.T ^ 2)⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 7 := by
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have aux_sym_8999 : 0 ≤ sc.T⁻¹ := inv_nonneg.mpr aux_sym_4786.le
  have h1 : sc.T ^ (-1 : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 7 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have e : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
  rw [e]
  nlinarith

theorem log_le_lem_583 {o a Θ : ℝ} (ho : 0 < o) (ha : 1 ≤ a) (hlo : Real.log o⁻¹ ≤ Θ)
    (h_step_45903 : a ≤ Θ ^ 2 / 2) (hΘ : 100 ≤ Θ) : Real.log (o / a)⁻¹ ≤ Θ ^ 2 := by
  have ha0 : 0 < a := by linarith
  rw [inv_div, div_eq_mul_inv, Real.log_mul ha0.ne' (inv_pos.mpr ho).ne']
  have : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
  nlinarith

theorem log_le_lem_801 {A κ Θ : ℝ} {j C : ℕ} (hΘ : 100 ≤ Θ) (hA : 1 ≤ A) (h_step_22731 : Real.log A ≤ Θ) (aux_sym_9197 : 1 ≤ C)
    (h_step_36125 : (C : ℝ) ≤ Θ) (h_step_9480 : 1 ≤ κ) (h_step_14765 : κ ≤ Θ) (hj1 : 1 ≤ j) (h_step_7188 : (j : ℝ) ≤ Θ) :
    1 ≤ A * (C : ℝ) ^ j * (κ * j) ^ C ∧ Real.log (3 * (A * (C : ℝ) ^ j * (κ * j) ^ C)) ≤ 4 * Θ ^ 3 := by
  have h_step_50827 : (1 : ℝ) ≤ C := by exact_mod_cast aux_sym_9197
  have h_step_32404 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h_step_1144 : 1 ≤ κ * j := one_le_mul_of_one_le_of_one_le h_step_9480 h_step_32404
  have hP1 : 1 ≤ (C : ℝ) ^ j := one_le_pow₀ h_step_50827
  have hP2 : 1 ≤ (κ * j) ^ C := one_le_pow₀ h_step_1144
  have h_step_14678 : 1 ≤ A * (C : ℝ) ^ j := one_le_mul_of_one_le_of_one_le hA hP1
  refine ⟨one_le_mul_of_one_le_of_one_le h_step_14678 hP2, ?_⟩
  have n1 : A * (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos h_step_14678).ne'
  have aux_sym_6544 : (κ * j) ^ C ≠ 0 := (lt_of_lt_of_le one_pos hP2).ne'
  have aux_sym_1186 : A * (C : ℝ) ^ j * (κ * j) ^ C ≠ 0 := mul_ne_zero n1 aux_sym_6544
  have aux_sym_9071 : A ≠ 0 := by linarith
  have aux_sym_9878 : (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos hP1).ne'
  rw [Real.log_mul (by norm_num) aux_sym_1186, Real.log_mul n1 aux_sym_6544, Real.log_mul aux_sym_9071 aux_sym_9878, Real.log_pow, Real.log_pow]
  have aux_sym_2187 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h_step_748 : Real.log C ≤ Θ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_step_13655 : Real.log (κ * j) ≤ Θ ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < κ * j by linarith)
    have : κ * j ≤ Θ * Θ := mul_le_mul h_step_14765 h_step_7188 (by linarith) (by linarith)
    nlinarith
  have h_step_26706 : 0 ≤ Real.log C := Real.log_nonneg h_step_50827
  have h_step_28993 : 0 ≤ Real.log (κ * j) := Real.log_nonneg h_step_1144
  have e1 : (j : ℝ) * Real.log C ≤ Θ * Θ := mul_le_mul h_step_7188 h_step_748 h_step_26706 (by linarith)
  have e2 : (C : ℝ) * Real.log (κ * j) ≤ Θ * Θ ^ 2 := mul_le_mul h_step_36125 h_step_13655 h_step_28993 (by linarith)
  have aux_sym_1323 : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have aux_sym_1492 : Θ ≤ Θ ^ 3 := by nlinarith
  have aux_sym_4257 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have aux_sym_9620 : (2 : ℝ) ≤ Θ ^ 3 := by nlinarith
  linarith

theorem dist_le_of_log_lem {w : aux_sym_9833.AuxNs1686} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (AuxStruct196 κ m → ℤ)}
    (hinj : Function.Injective (finsetDef_400 𝓔 N)) {aux_sym_2776 Θ δ : ℝ} (h1 : 1 ≤ aux_sym_2776)
    (hR : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) (hΘ : 100 ≤ Θ) (h_step_24126 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2)
    (h_step_35672 : Real.log (3 * aux_sym_2776) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h_step_20589 : Real.log δ⁻¹ ≤ Θ ^ 2)
    (X : aux_sym_1797 → aux_sym_8954 𝓔 N) (hX : AuxNs2909 X) :
    ∃ u : w.A.M.F, aux_sym_740 u (Θ ^ 8) ∧ dist u (aux_sym_9505 w.A.toAuxStruct53 X) ≤ δ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have h_step_7507 : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have h_step_41279 : 0 < σ := by linarith
  have hH : aux_sym_4249.aux_sym_1256.H X ≤ σ ^ 2 := by
    have hb := aux_sym_10207.Filter.MeasureFilterNs8.log_le_of_finset_lem_2 hinj h1 hR X hX
    have h_step_17229 : 0 ≤ Real.log (3 * aux_sym_2776) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * aux_sym_2776) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul h_step_24126 h_step_35672 h_step_17229 (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have aux_sym_7858 : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  obtain ⟨y, hy, h_step_33282, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 (Z := X) hX.1 hσ1 hδ hδ1 hH
  refine ⟨y, hy.range.mono ?_, h_step_33282⟩
  have hL : Real.log (σ / δ) = Real.log σ + Real.log δ⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul h_step_41279.ne' (inv_pos.mpr hδ).ne']
  have h_step_20021 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos h_step_41279
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have aux_sym_10106 : 0 ≤ Θ ^ 6 := by positivity
  calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 3) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 120 * Θ ^ 6 := by rw [hσ]; ring
    _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right (by nlinarith) aux_sym_10106
    _ = Θ ^ 8 := by ring

theorem dist_le_of_log_finset_lem {w : aux_sym_9833.AuxNs1686} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (AuxStruct196 κ m → ℤ)}
    (hinj : Function.Injective (finsetDef_400 𝓔 N)) {aux_sym_2776 Θ δ : ℝ} (h1 : 1 ≤ aux_sym_2776)
    (hR : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) (hΘ : 100 ≤ Θ) (hm1 : 1 ≤ m) (h_step_22233 : (m : ℝ) ≤ Θ)
    (h_step_24126 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2) (h_step_35672 : Real.log (3 * aux_sym_2776) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h_step_20589 : Real.log δ⁻¹ ≤ Θ ^ 2) (v : AuxNs269) (X : aux_sym_1797 → aux_sym_8954 𝓔 N) (hX : AuxNs2909 X) :
    ∃ u : w.A.M.F, aux_sym_740 u (Θ ^ 10) ∧ dist u ((auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)).Y X) ≤ δ := by
  have h_step_16459 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have h_step_7507 : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have h_step_41279 : 0 < σ := by linarith
  have h_step_49230 : (κ : ℝ) * (m + 1) * Real.log (3 * aux_sym_2776) ≤ σ ^ 2 := by
    have h_step_17229 : 0 ≤ Real.log (3 * aux_sym_2776) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * aux_sym_2776) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul h_step_24126 h_step_35672 h_step_17229 (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have aux_sym_7858 : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  have aux_sym_6035 : 0 < δ / m := div_pos hδ hm0
  have h_step_48259 : δ / m ≤ 1 := (div_le_one hm0).mpr (by linarith)
  have h := aux_sym_10207.AuxNs1162.log_of_nnreal_finset_lem (w := w) hinj h1 hR v 1 hσ1 h_step_49230 aux_sym_6035 h_step_48259
  obtain ⟨u, hu, hd⟩ := h X hX
  have hL : Real.log (σ / (δ / m)) = Real.log σ + Real.log m + Real.log δ⁻¹ := by
    rw [div_div_eq_mul_div, div_eq_mul_inv, Real.log_mul (mul_pos h_step_41279 hm0).ne' (inv_pos.mpr hδ).ne',
      Real.log_mul h_step_41279.ne' hm0.ne']
  have h_step_20021 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos h_step_41279
  have hlm : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
  have hA : 1 + Real.log (σ / (δ / m)) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ + Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have hr : ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m))))) ≤ Θ ^ 10 := by
    rw [NNReal.coe_one, one_mul]
    have aux_sym_5336 : 20 * σ * (1 + Real.log (σ / (δ / m))) ≤ 20 * σ * (3 * Θ ^ 3) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have h_step_37854 : 0 ≤ 20 * σ * (1 + Real.log (σ / (δ / m))) := by
      have : 0 ≤ Real.log (σ / (δ / m)) := by
        rw [hL]
        have a1 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
        have a2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg h_step_16459
        have a3 : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg (one_le_inv₀ hδ |>.mpr hδ1)
        linarith
      positivity
    have aux_sym_5555 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m)))) ≤ Θ * (20 * σ * (3 * Θ ^ 3)) :=
      mul_le_mul h_step_22233 aux_sym_5336 h_step_37854 (by linarith)
    have aux_sym_3657 : Θ * (20 * σ * (3 * Θ ^ 3)) = 120 * Θ ^ 7 := by rw [hσ]; ring
    have h7 : 0 ≤ Θ ^ 7 := by positivity
    have aux_sym_9236 : 120 * Θ ^ 7 ≤ Θ ^ 10 := by
      have aux_sym_10327 : Θ ^ 10 = Θ ^ 3 * Θ ^ 7 := by ring
      have h120 : (120 : ℝ) ≤ Θ ^ 3 := by nlinarith
      rw [aux_sym_10327]; exact mul_le_mul_of_nonneg_right h120 h7
    linarith
  refine ⟨u, hu.mono hr, ?_⟩
  change dist u ((1 : ℝ≥0) • (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)).Y X) ≤ ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (δ / m)) at hd
  have e : (m : ℝ) * (δ / m) = δ := by field_simp
  rw [one_smul, NNReal.coe_one, one_mul, e] at hd
  exact hd

end aux_sym_10207.AuxNs77.AuxNs909.MeasureFilterNs25

