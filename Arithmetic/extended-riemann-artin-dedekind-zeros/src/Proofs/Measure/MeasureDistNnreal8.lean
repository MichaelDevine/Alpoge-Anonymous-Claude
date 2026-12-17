module

public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureZmodDistDefs
import Proofs.Measure.MeasureDistLogLe17
import Proofs.Measure.MeasureMatrixDet24
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasureLinIndepZmodEq2
import Proofs.Measure.MeasureRingHomEventually

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs207

variable {Γ : Type} [Fintype Γ]

theorem aux_lem_8105 (y : AuxStruct302 w Γ) (X₀ : aux_sym_1797 → Γ) (h_step_36059 : AuxNs2909 X₀) {R D o : ℝ}
    (h : w.aux_sym_49 (y.Y X₀) R D o) : AuxNs243 y R D o := by
  intro X hX
  obtain ⟨g, rfl⟩ := AuxNs2909.conj h_step_36059 hX
  obtain ⟨u, hu, hd⟩ := h
  rw [← y.eqv g X₀ h_step_36059]
  refine ⟨g • u, IsRat.g w.aux_sym_8186 hu g, ?_⟩
  rw [_root_.dist_smul]
  exact hd

theorem dist_le_of_nnreal_lem_11 {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ} (hν : Function.Injective ν) {t : ℝ≥0}
    (ht : 1 ≤ t) {R₀ : ℕ} {z : Fin k → AuxStruct302 w Γ} {R D o : ℝ} (h : ∀ v, AuxNs243 (z v) R D o)
    (hR : t * (R + o) + 4 ≤ R₀) (X₀ : aux_sym_1797 → Γ) (h_step_36059 : AuxNs2909 X₀) :
    ∃ (aux_sym_9820 : Fin k → w.A.M.F) (hz : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_9820 v) R₀),
      (∀ v, w.A.AuxNs1526 (aux_sym_9820 v)) ∧ (∀ v, w.d.D (aux_sym_9820 v) ≤ t * D) ∧
      (∀ v, dist (aux_sym_9820 v) (t • (z v).Y X₀) ≤ t * o + 4) ∧
      ∀ pt : ℤ × ℤ, auxDef_4804 ν pt →
        AuxNs243 (aux_sym_5632 hν pt t R₀ z) (R₀ / t + o + 5 / t)
          (w.d.D ((auxDef_7061 hν aux_sym_9820 R₀ hz).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 10 / t) := by
  classical
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have aux_sym_799 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have aux_sym_9449 : (0 : ℝ) < t := lt_of_lt_of_le one_pos aux_sym_799
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  have aux_sym_7550 : (0 : ℝ) < k * t := mul_pos aux_sym_6142 aux_sym_9449
  have hu0 : ∀ v, ∃ u : w.A.M.F, IsRat w.d u R D ∧ dist u ((z v).Y X₀) ≤ o := fun v => h v X₀ h_step_36059
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg t.2 ho
  have h_step_17170 : (t : ℝ) * R + 2 * 1 ≤ R₀ := by nlinarith
  have hr : ∀ v, ∃ y' : w.A.M.F, w.A.AuxNs1526 y' ∧ AuxNs3783 y' 1 (t * R + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u v) ≤ 2 * 1 ∧ |y'.aux_sym_181| ≤ 2 * 1 := by
    intro v
    obtain ⟨y', h1, h2, h3, h4, h5, -, -⟩ := AuxNs3641.dist_le_lem_353 w.aux_sym_8186 ((hu v).smul w.aux_sym_8186 t) one_pos
    exact ⟨y', h1, h2, h3, h4, h5⟩
  choose aux_sym_9820 hfin h_step_6298 hD hdu h_step_47938 using hr
  have aux_sym_9320 : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_9820 v) R₀ := by
    intro v
    obtain ⟨m1, aux_sym_1112, aux_sym_9946⟩ := h_step_6298 v
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · apply top_unique
      rw [← aux_sym_1112]
      exact (aux_sym_9820 v).anti (by linarith)
    · apply aux_sym_9946
      push_cast
      linarith
  have h_step_23054 : ∀ v, (aux_sym_9820 v).aux_decl_133 (R₀ : ℝ≥0) = aux_sym_9820 v := by
    intro v
    obtain ⟨m1, aux_sym_1112, aux_sym_9946⟩ := h_step_6298 v
    apply aux_sym_6440.ext
    funext a
    rw [aux_sym_6440.aux_sym_7525]
    split_ifs with h1 h2
    · symm
      apply top_unique
      rw [← aux_sym_1112]
      exact (aux_sym_9820 v).anti (by push_cast at h1; linarith)
    · rfl
    · symm
      apply aux_sym_9946
      push_cast at h2
      linarith
  have h_step_24935 : ∀ v, dist (aux_sym_9820 v) (t • (z v).Y X₀) ≤ t * o + 2 := by
    intro v
    calc dist (aux_sym_9820 v) (t • (z v).Y X₀) ≤ dist (aux_sym_9820 v) (t • u v) + dist (t • u v) (t • (z v).Y X₀) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
          exact add_le_add (hdu v) (mul_le_mul_of_nonneg_left (hud v) t.2)
      _ = t * o + 2 := by ring
  have h_step_17 : ∀ v, dist (aux_sym_9820 v) (aux_sym_10033.aux_decl_664 R₀ (t • (z v).Y X₀)) ≤ t * o + 3 := by
    intro v
    set x := t • (z v).Y X₀ with hx
    have e1 : dist (x.aux_decl_133 (R₀ : ℝ≥0)) (aux_sym_10033.aux_decl_664 R₀ x) ≤ 1 := by
      have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos (x.aux_decl_133 (R₀ : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have e2 : dist (aux_sym_9820 v) (x.aux_decl_133 (R₀ : ℝ≥0)) ≤ dist (aux_sym_9820 v) x := by
      calc dist (aux_sym_9820 v) (x.aux_decl_133 (R₀ : ℝ≥0)) = dist ((aux_sym_9820 v).aux_decl_133 (R₀ : ℝ≥0)) (x.aux_decl_133 (R₀ : ℝ≥0)) := by
            rw [h_step_23054 v]
        _ ≤ dist (aux_sym_9820 v) x := by simpa using (aux_sym_6440.of_nnreal_lem_366 (R₀ : ℝ≥0)).dist_le_mul (aux_sym_9820 v) x
    calc dist (aux_sym_9820 v) (aux_sym_10033.aux_decl_664 R₀ x) ≤ dist (aux_sym_9820 v) (x.aux_decl_133 (R₀ : ℝ≥0)) + dist (x.aux_decl_133 (R₀ : ℝ≥0)) (aux_sym_10033.aux_decl_664 R₀ x) :=
          dist_triangle _ _ _
      _ ≤ (t * o + 2) + 1 := add_le_add (e2.trans (h_step_24935 v)) e1
      _ = t * o + 3 := by ring
  refine ⟨aux_sym_9820, aux_sym_9320, hfin, hD, fun v => (h_step_24935 v).trans (by linarith), fun pt aux_sym_2202 => ?_⟩
  obtain ⟨hg, hoff⟩ := aux_sym_2202
  have hcop : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have h_step_18213 : ∀ v, aux_sym_439 (ν v) 0 0 * pt.1 + aux_sym_439 (ν v) 0 1 * pt.2 ≠ 0 := by
    intro v h'
    apply hoff v
    simp [aux_sym_439] at h'
    linarith
  set E := auxDef_7061 hν aux_sym_9820 R₀ aux_sym_9320 with hE
  have h_step_6368 : E.aux_sym_10349 (aux_sym_154 pt) :=
    of_matrix_det_lem_11 (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν) hcop h_step_18213 aux_sym_9820 R₀ aux_sym_9320
  have aux_sym_2439 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := h_step_6368.1
  have hF : E.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)) = E.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)) := aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E h_step_6368
  have h_step_30989 : w.A.AuxNs1526 (E.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [hF]
    exact aux_sym_279.aux_lem_29929 E hfin _
  have h_step_10213 : (E.aux_sym_5734 : ℝ) = k * R₀ := eq_of_matrix_det_lem_13 _ _ _ aux_sym_9820 R₀ aux_sym_9320
  have h_step_34781 : aux_sym_740 (E.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) (k * R₀) := by
    rw [← h_step_10213]
    exact aux_lem_5951 (aux_sym_10033.AuxStruct29.aux_lem_3719 E aux_sym_2439)
  have h_step_21181 : |(E.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_181| ≤ 2 * k := by
    rw [aux_sym_10033.AuxStruct29.sum_eq_lem_765 E aux_sym_2439]
    calc |∑ v, (E.z v).aux_sym_181| ≤ ∑ v, |(E.z v).aux_sym_181| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by
          have := h_step_47938 v
          exact le_trans this (by norm_num)
      _ = 2 * k := by simp [mul_comm]
  set ξ : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hξ
  have h_step_32563 : (ξ : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hξ]
    push_cast
    ring
  have aux_sym_8683 := (IsRat.aux_sym_2728 w.aux_sym_8186 h_step_30989 h_step_34781).smul w.aux_sym_8186 ξ
  apply aux_lem_8105 _ X₀ h_step_36059
  refine ⟨ξ • (E.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728, aux_sym_8683.mono ?_ ?_, ?_⟩
  · rw [h_step_32563]
    have h1 : ((k : ℝ) * t)⁻¹ * (k * R₀ + |(E.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_181|) ≤
        ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr aux_sym_7550.le)
    have h2 : ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) = R₀ / t + 2 / t := by
      field_simp
    have h3 : (0 : ℝ) ≤ 3 / t := by positivity
    have h4 : (R₀ : ℝ) / t + o + 5 / t = R₀ / t + 2 / t + (o + 3 / t) := by ring
    rw [h4]
    linarith
  · apply le_of_eq
    rw [h_step_32563, div_eq_inv_mul]
  · show dist (ξ • (E.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728)
      (ξ • ((nnrealDef_29 hν t R₀ z X₀).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728) ≤ o + 10 / t
    rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
    have aux_sym_1538 := aux_sym_10033.dist_sum_le_lem_20 E (nnrealDef_29 hν t R₀ z X₀) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) aux_sym_2439
    have aux_sym_5488 : ∑ v, dist (E.z v) ((nnrealDef_29 hν t R₀ z X₀).z v) ≤ k * (t * o + 3) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => h_step_17 v
        _ = k * (t * o + 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_step_56180 := aux_sym_6440.dist_le_lem_184 hm (E.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((nnrealDef_29 hν t R₀ z X₀).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
    have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) = o + 3 / t := by
      field_simp
    have aux_sym_10106 : (3 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) aux_sym_9449.le
    calc (ξ : ℝ) * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) := by
          rw [h_step_32563]
          exact mul_le_mul_of_nonneg_left (h_step_56180.trans (aux_sym_1538.trans aux_sym_5488)) (inv_nonneg.mpr aux_sym_7550.le)
      _ ≤ o + 10 / t := by rw [h5]; linarith

end AuxNs207

end aux_sym_10207
