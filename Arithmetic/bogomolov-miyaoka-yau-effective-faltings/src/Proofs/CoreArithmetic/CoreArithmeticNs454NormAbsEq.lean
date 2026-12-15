import Mathlib

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56.CoreArithmeticNs454

private lemma norm_abs_eq_lem_2 (i : Fin 3) (t : ℝ) : ‖(Pi.single i t : Fin 3 → ℝ)‖ = |t| := by
  rw [← Real.norm_eq_abs]
  exact Pi.norm_single (G := fun _ : Fin 3 => ℝ) t

private lemma norm_abs_le_lem_162 (z : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    ‖z + Pi.single i t‖ ≤ ‖z‖ + |t| := by
  rw [← norm_abs_eq_lem_2 i t]
  exact norm_add_le z _

private lemma norm_abs_le_lem_154 (z : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    ‖z - Pi.single i t‖ ≤ ‖z‖ + |t| := by
  rw [← norm_abs_eq_lem_2 i t]
  exact norm_sub_le z _

private lemma core_arithmetic_eq_lem_22702 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) (t : ℝ) :
    D (Pi.single i t) = t * D (Pi.single i 1) := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem core_arithmetic_prop_of_norm_abs_lem {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {D : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {δ r l : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r) (hl : 1 ≤ l) (h_le_hyp_5990 : 1 ≤ min r 1 / 2 * l * δ)
    (h_sum_eq_hyp_28 : 2 * (1 + c) ≤ r * l)
    (hE : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l →
      |v (l • x + z) - l ^ (n + 1) * v x - l ^ n * D z| ≤ δ * l ^ n * ‖z‖)
    {y : Fin 3 → ℝ} (hy : ‖y - l • x‖ ≤ 1) {h h' b' : ℝ} {b : Fin 3 → ℝ}
    (h1 : v (y - Pi.single 0 l⁻¹) ≤ h') (h2 : ∀ t, h' + t * b' ≤ v (y + Pi.single 0 t))
    (h3 : h' + c * b' ≤ h) (h4 : ∀ i t, h + t * b i ≤ v (y + Pi.single 0 (c : ℝ) + Pi.single i t)) :
    l ^ n * (c * D (Pi.single 0 1) - (1 + c) * (‖D‖ + 4) * δ) ≤
        h - l ^ (n + 1) * v x - l ^ n * D (y - l • x) ∧
      h - l ^ (n + 1) * v x - l ^ n * D (y - l • x) ≤ l ^ n * (c * D (Pi.single 0 1) + (1 + c) * δ) ∧
      ∀ i, |b i - l ^ n * D (Pi.single i 1)| ≤ l ^ n * ((2 + c + (1 + c) * (‖D‖ + 4)) * δ) := by
  set τ := min r 1 / 2 with h_step_hyp_22742
  set e := y - l • x with h_step_hyp_48986
  set G := ‖D‖ with h_step_hyp_17858
  set L := l ^ n with h_log_abs_hyp_20
  set P := l ^ (n + 1) with h_step_hyp_50862
  set V := v x with h_step_hyp_56340
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have h_le_hyp_4022 : 0 < L := pow_pos h_ne_zero_hyp_608 n
  have h_ne_zero_hyp_1506 : 0 ≤ G := norm_nonneg D
  have h_le_hyp_8702 : 0 < τ := by
    have : 0 < min r 1 := lt_min hr one_pos
    linarith
  have h_step_hyp_45300 : τ ≤ r / 2 := by
    have : min r 1 ≤ r := min_le_left r 1
    linarith
  have hτ1 : τ ≤ 1 / 2 := by
    have : min r 1 ≤ 1 := min_le_right r 1
    linarith
  set u := τ * l with h_step_hyp_42056
  have hu0 : 0 < u := mul_pos h_le_hyp_8702 h_ne_zero_hyp_608
  have h_mem_hyp_4244 : 1 ≤ u * δ := by rw [h_step_hyp_42056]; linarith
  have hu1 : 1 ≤ u := by nlinarith
  have h_le_hyp_10776 : 2 ≤ r * l := by nlinarith
  have complex_analytic_ne_zero_lem_68 : u ≤ r * l / 2 := by
    rw [h_step_hyp_42056]
    have := mul_le_mul_of_nonneg_right h_step_hyp_45300 h_ne_zero_hyp_608.le
    linarith
  have h_lt_hyp_400 : 0 < l⁻¹ := inv_pos.mpr h_ne_zero_hyp_608
  have h_le_hyp_7292 : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have h_le_hyp_8962 : l⁻¹ ≤ δ := by
    have h' : l⁻¹ ≤ τ * δ := by
      rw [inv_le_iff_one_le_mul₀ h_ne_zero_hyp_608]
      nlinarith
    nlinarith
  have hbound : ∀ z, |D z| ≤ G * ‖z‖ := fun z => by
    simpa [Real.norm_eq_abs] using D.le_opNorm z
  have hgi : ∀ i, |D (Pi.single i 1)| ≤ G := fun i => by
    have := hbound (Pi.single i 1)
    rwa [norm_abs_eq_lem_2, abs_one, mul_one] at this
  have IsSumExistsPred28 : |D e| ≤ G := by
    have := hbound e
    nlinarith [norm_nonneg e]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ z, ‖z‖ ≤ r * l → P * V + L * D z - δ * L * ‖z‖ ≤ v (l • x + z) := fun z hz => by
    have := (abs_le.mp (hE z hz)).1
    linarith
  have h_eq_hyp_3182 : ∀ z, ‖z‖ ≤ r * l → v (l • x + z) ≤ P * V + L * D z + δ * L * ‖z‖ := fun z hz => by
    have := (abs_le.mp (hE z hz)).2
    linarith
  have hy' : y = l • x + e := by rw [h_step_hyp_48986]; abel
  set matrixLinearDef_936 := D (Pi.single 0 1) with h_step_hyp_40062
  have hv1 : P * V + L * D e - L * (l⁻¹ * matrixLinearDef_936) - 2 * δ * L ≤ v (y - Pi.single 0 l⁻¹) := by
    have hz : ‖e - Pi.single 0 l⁻¹‖ ≤ 2 := by
      have := norm_abs_le_lem_154 e 0 l⁻¹
      rw [abs_of_pos h_lt_hyp_400] at this
      linarith
    have := polynomial_rings_le_of_mvpoly_poly_lem_152 (e - Pi.single 0 l⁻¹) (by linarith)
    rw [map_sub, core_arithmetic_eq_lem_22702] at this
    have matrix_linear_exists_lem_288 : l • x + (e - Pi.single 0 l⁻¹) = y - Pi.single 0 l⁻¹ := by rw [hy']; abel
    rw [matrix_linear_exists_lem_288] at this
    have : δ * L * ‖e - Pi.single 0 l⁻¹‖ ≤ δ * L * 2 :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  have matrix_linear_eq_lem_4296 : v (y + Pi.single 0 (-u)) ≤ P * V + L * D e - L * (u * matrixLinearDef_936) + δ * L * (1 + u) := by
    have hz : ‖e + Pi.single 0 (-u)‖ ≤ 1 + u := by
      have := norm_abs_le_lem_162 e 0 (-u)
      rw [abs_neg, abs_of_pos hu0] at this
      linarith
    have := h_eq_hyp_3182 (e + Pi.single 0 (-u)) (by linarith)
    rw [map_add, core_arithmetic_eq_lem_22702] at this
    have matrix_linear_exists_lem_288 : l • x + (e + Pi.single 0 (-u)) = y + Pi.single 0 (-u) := by rw [hy']; abel
    rw [matrix_linear_exists_lem_288] at this
    have : δ * L * ‖e + Pi.single 0 (-u)‖ ≤ δ * L * (1 + u) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    nlinarith
  have hb' : L * (matrixLinearDef_936 - (G + 4) * δ) ≤ b' := by
    have h2' := h2 (-u)
    have key : u * (L * (matrixLinearDef_936 - (G + 4) * δ)) ≤ u * b' := by
      have hg0 : l⁻¹ * matrixLinearDef_936 ≤ G := by
        have h' : l⁻¹ * matrixLinearDef_936 ≤ l⁻¹ * |matrixLinearDef_936| := mul_le_mul_of_nonneg_left (le_abs_self matrixLinearDef_936) h_lt_hyp_400.le
        have h'' : l⁻¹ * |matrixLinearDef_936| ≤ 1 * G := mul_le_mul h_le_hyp_7292 (hgi 0) (abs_nonneg _) zero_le_one
        linarith
      have h_eq_hyp_1326 : L * (u * matrixLinearDef_936) - L * (l⁻¹ * matrixLinearDef_936) - δ * L * (3 + u) ≤ u * b' := by linarith
      have val_fld_4290 : L * (G + 3) ≤ L * ((G + 3) * (u * δ)) := by
        apply mul_le_mul_of_nonneg_left _ h_le_hyp_4022.le
        exact le_mul_of_one_le_right (by linarith) h_mem_hyp_4244
      have h_step_hyp_54720 : L * (l⁻¹ * matrixLinearDef_936) ≤ L * G := mul_le_mul_of_nonneg_left hg0 h_le_hyp_4022.le
      have h_step_hyp_12180 : δ * L ≤ 1 * L := mul_le_mul_of_nonneg_right hδ1 h_le_hyp_4022.le
      linarith
    exact le_of_mul_le_mul_left key hu0
  have h_step_hyp_61370 : L * (c * matrixLinearDef_936 - (1 + c) * (G + 4) * δ) ≤ h - P * V - L * D e := by
    have hg0 : l⁻¹ * matrixLinearDef_936 ≤ G * δ := by
      have := hgi 0
      have : l⁻¹ * matrixLinearDef_936 ≤ l⁻¹ * |matrixLinearDef_936| := mul_le_mul_of_nonneg_left (le_abs_self matrixLinearDef_936) h_lt_hyp_400.le
      have : l⁻¹ * |matrixLinearDef_936| ≤ δ * G := mul_le_mul h_le_hyp_8962 (hgi 0) (abs_nonneg _) hδ.le
      linarith
    have hcb : c * (L * (matrixLinearDef_936 - (G + 4) * δ)) ≤ c * b' := mul_le_mul_of_nonneg_left hb' hc0
    have : L * (l⁻¹ * matrixLinearDef_936) ≤ L * (G * δ) := mul_le_mul_of_nonneg_left hg0 h_le_hyp_4022.le
    have : 0 ≤ δ * L := by positivity
    linarith
  refine ⟨h_step_hyp_61370, ?_, ?_⟩
  ·
    have h_eq_hyp_5498 := h4 0 0
    rw [Pi.single_zero, add_zero, zero_mul, add_zero] at h_eq_hyp_5498
    have hz : ‖e + Pi.single 0 (c : ℝ)‖ ≤ 1 + c := by
      have := norm_abs_le_lem_162 e 0 (c : ℝ)
      rw [abs_of_nonneg hc0] at this
      linarith
    have := h_eq_hyp_3182 (e + Pi.single 0 (c : ℝ)) (by linarith)
    rw [map_add, core_arithmetic_eq_lem_22702] at this
    have matrix_linear_exists_lem_288 : l • x + (e + Pi.single 0 (c : ℝ)) = y + Pi.single 0 (c : ℝ) := by rw [hy']; abel
    rw [matrix_linear_exists_lem_288] at this
    have : δ * L * ‖e + Pi.single 0 (c : ℝ)‖ ≤ δ * L * (1 + c) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  ·
    intro i
    set gi := D (Pi.single i 1) with h_step_hyp_23386
    set C1 := (1 + c) * (G + 4) with val_fld_5610
    have val_fld_5610 : 0 ≤ C1 := by positivity
    have h_step_hyp_57970 : ∀ s : ℝ, |s| = u →
        v (y + Pi.single 0 (c : ℝ) + Pi.single i s) ≤ P * V + L * D e + L * (c * matrixLinearDef_936) + L * (s * gi)
          + δ * L * (1 + c + u) := by
      intro s hs
      have hz : ‖e + Pi.single 0 (c : ℝ) + Pi.single i s‖ ≤ 1 + c + u := by
        have h_eq_hyp_8490 := norm_abs_le_lem_162 (e + Pi.single 0 (c : ℝ)) i s
        have h2' := norm_abs_le_lem_162 e 0 (c : ℝ)
        rw [abs_of_nonneg hc0] at h2'
        rw [hs] at h_eq_hyp_8490
        linarith
      have := h_eq_hyp_3182 (e + Pi.single 0 (c : ℝ) + Pi.single i s) (by linarith)
      rw [map_add, map_add, core_arithmetic_eq_lem_22702 D 0, core_arithmetic_eq_lem_22702 D i] at this
      have matrix_linear_exists_lem_288 : l • x + (e + Pi.single 0 (c : ℝ) + Pi.single i s) =
          y + Pi.single 0 (c : ℝ) + Pi.single i s := by rw [hy']; abel
      rw [matrix_linear_exists_lem_288] at this
      have : δ * L * ‖e + Pi.single 0 (c : ℝ) + Pi.single i s‖ ≤ δ * L * (1 + c + u) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      linarith
    have h_step_hyp_15458 := h_step_hyp_57970 u (abs_of_pos hu0)
    have h_step_hyp_18906 := h_step_hyp_57970 (-u) (by rw [abs_neg, abs_of_pos hu0])
    have h_eq_hyp_4210 := h4 i u
    have h_le_hyp_14694 := h4 i (-u)
    have mvpoly_poly_ideal_exists_lem_42 : u * (b i - L * gi) ≤ L * δ * (1 + c + C1 + u) := by linarith
    have hdn : -(L * δ * (1 + c + C1 + u)) ≤ u * (b i - L * gi) := by linarith
    have hfin : L * δ * (1 + c + C1 + u) ≤ u * (L * ((2 + c + C1) * δ)) := by
      have h' : (1 + c + C1) * 1 ≤ (1 + c + C1) * u := mul_le_mul_of_nonneg_left hu1 (by positivity)
      have h_le_hyp_8186 : 0 ≤ L * δ := by positivity
      have := mul_le_mul_of_nonneg_left h' h_le_hyp_8186
      linarith
    rw [abs_le]
    constructor
    · have : u * (-(L * ((2 + c + C1) * δ))) ≤ u * (b i - L * gi) := by linarith
      exact le_of_mul_le_mul_left this hu0
    · exact le_of_mul_le_mul_left (by linarith) hu0

end Arithmetic2.MilnorWood.CoreArithmeticNs56.CoreArithmeticNs454
