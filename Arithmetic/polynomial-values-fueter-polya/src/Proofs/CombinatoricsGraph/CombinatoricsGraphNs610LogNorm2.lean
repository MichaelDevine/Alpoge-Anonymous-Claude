module
public import Proofs.AbelianHeights.CombinatoricsGraphNs610DataMvpolyPolyNat

public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610

private def logNormDef_2 (R : ℝ) (z : ℂ) : ℕ := ⌊Real.log ‖z‖ + R⌋₊

private def expDef_26 (R θ : ℝ) (z : ℂ) : ℝ := θ * Real.exp (logNormDef_2 R z - R) / 2

private def IsCoreArithmeticExistsPred54 (R θ : ℝ) (z : ℂ) : ℕ × ℕ × ℕ :=
  (logNormDef_2 R z, ⌊z.re / expDef_26 R θ z + 6 / θ⌋₊, ⌊z.im / expDef_26 R θ z + 6 / θ⌋₊)

private lemma exp_norm_le_of_log_lem_6 {R : ℝ} {z : ℂ} (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    Real.exp (logNormDef_2 R z - R) ≤ ‖z‖ ∧ ‖z‖ < 3 * Real.exp (logNormDef_2 R z - R) ∧
      logNormDef_2 R z ≤ ⌊2 * R⌋₊ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨h1, h2⟩ := abs_le.mp hR
  have h0 : 0 ≤ Real.log ‖z‖ + R := by linarith
  have hlo : (logNormDef_2 R z : ℝ) ≤ Real.log ‖z‖ + R := Nat.floor_le h0
  have hhi : Real.log ‖z‖ + R < logNormDef_2 R z + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_, Nat.floor_le_floor (by linarith)⟩
  · calc Real.exp (logNormDef_2 R z - R) ≤ Real.exp (Real.log ‖z‖) := Real.exp_le_exp.mpr (by linarith)
      _ = ‖z‖ := Real.exp_log hn
  · calc ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log hn).symm
      _ < Real.exp (logNormDef_2 R z - R + 1) := Real.exp_lt_exp.mpr (by linarith)
      _ = Real.exp (logNormDef_2 R z - R) * Real.exp 1 := Real.exp_add _ _
      _ ≤ Real.exp (logNormDef_2 R z - R) * 3 := by
          gcongr; exact Real.exp_one_lt_d9.le.trans (by norm_num)
      _ = 3 * Real.exp (logNormDef_2 R z - R) := mul_comm _ _

private lemma combinatorics_graph_le_of_abs_lem_14 {θ E x : ℝ} (hθ : 0 < θ) (hE : 0 < E) (hx : |x| < 3 * E) :
    0 ≤ x / (θ * E / 2) + 6 / θ ∧ x / (θ * E / 2) + 6 / θ ≤ 12 / θ := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have key : x / (θ * E / 2) + 6 / θ = (2 * x + 6 * E) / (θ * E) := by field_simp
  rw [key]
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) hθ]
  nlinarith

private lemma abs_lt_lem_184 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊x⌋₊ = ⌊y⌋₊) :
    |x - y| < 1 := by
  have a1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have a2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have mvpoly_poly_eq_lem_1986 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have polynomial_rings_eq_lem_4406 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have e : (⌊x⌋₊ : ℝ) = ⌊y⌋₊ := by rw [h]
  rw [abs_lt]
  constructor <;> linarith

private lemma abs_lt_lem_256 {s c x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x / s + c) (hy : 0 ≤ y / s + c)
    (h : ⌊x / s + c⌋₊ = ⌊y / s + c⌋₊) : |x - y| < s := by
  have := abs_lt_lem_184 hx hy h
  rw [show x / s + c - (y / s + c) = (x - y) / s by ring, abs_div, abs_of_pos hs, div_lt_one hs] at this
  exact this

private lemma combinatorics_graph_le_of_log_norm_lem {R θ : ℝ} {z : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    (0 ≤ z.re / expDef_26 R θ z + 6 / θ ∧ z.re / expDef_26 R θ z + 6 / θ ≤ 12 / θ) ∧
      (0 ≤ z.im / expDef_26 R θ z + 6 / θ ∧ z.im / expDef_26 R θ z + 6 / θ ≤ 12 / θ) := by
  obtain ⟨-, h2, -⟩ := exp_norm_le_of_log_lem_6 hz hR
  have hE := Real.exp_pos (logNormDef_2 R z - R)
  exact ⟨combinatorics_graph_le_of_abs_lem_14 hθ hE ((Complex.abs_re_le_norm z).trans_lt h2),
    combinatorics_graph_le_of_abs_lem_14 hθ hE ((Complex.abs_im_le_norm z).trans_lt h2)⟩

private lemma norm_le_of_log_lem {R θ : ℝ} {z w : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (h_mem_hyp_2100 : |Real.log ‖z‖| ≤ R)
    (hw : w ≠ 0) (h_step_hyp_28538 : |Real.log ‖w‖| ≤ R) (h : IsCoreArithmeticExistsPred54 R θ z = IsCoreArithmeticExistsPred54 R θ w) : ‖z - w‖ ≤ θ * ‖z‖ := by
  simp only [IsCoreArithmeticExistsPred54, Prod.mk.injEq] at h
  obtain ⟨hj, core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩ := h
  have h_step_hyp_57970 : expDef_26 R θ w = expDef_26 R θ z := by simp only [expDef_26, hj]
  rw [h_step_hyp_57970] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  obtain ⟨⟨matrix_linear_eq_lem_13028, -⟩, hz2, -⟩ := combinatorics_graph_le_of_log_norm_lem (R := R) hθ hz h_mem_hyp_2100
  obtain ⟨⟨hw1, -⟩, core_arithmetic_exists_lem_718, -⟩ := combinatorics_graph_le_of_log_norm_lem (R := R) hθ hw h_step_hyp_28538
  rw [h_step_hyp_57970] at hw1 core_arithmetic_exists_lem_718
  have hE := Real.exp_pos (logNormDef_2 R z - R)
  have hs : 0 < expDef_26 R θ z := by unfold expDef_26; positivity
  have has_deriv_deriv_eq_of_diff_lem_2 := abs_lt_lem_256 hs matrix_linear_eq_lem_13028 hw1 core_arithmetic_eq_of_has_deriv_lem_2
  have dim := abs_lt_lem_256 hs hz2 core_arithmetic_exists_lem_718 core_arithmetic_eq_of_has_deriv_lem
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := (exp_norm_le_of_log_lem_6 hz h_mem_hyp_2100).1
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * expDef_26 R θ z := by rw [Complex.sub_re, Complex.sub_im]; linarith
    _ = θ * Real.exp (logNormDef_2 R z - R) := by unfold expDef_26; ring
    _ ≤ θ * ‖z‖ := by gcongr

theorem card_le_lem_4 : ConvexMeasureNs20 := by
  intro α T f R θ M hR hθ h_le_hyp_10488 hT hM
  classical
  have h_step_hyp_6472 : T.image (fun a => IsCoreArithmeticExistsPred54 R θ (f a)) ⊆
      Finset.range (⌊2 * R⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨coeff_ne_zero_of_val_lem, diff_on_diff_exists_lem_8⟩ := hT a ha
    obtain ⟨⟨-, h1⟩, -, h2⟩ := combinatorics_graph_le_of_log_norm_lem (R := R) hθ coeff_ne_zero_of_val_lem diff_on_diff_exists_lem_8
    simp only [IsCoreArithmeticExistsPred54, Finset.mem_product, Finset.mem_range, Nat.lt_add_one_iff]
    exact ⟨(exp_norm_le_of_log_lem_6 coeff_ne_zero_of_val_lem diff_on_diff_exists_lem_8).2.2, Nat.floor_le_floor h1, Nat.floor_le_floor h2⟩
  have hcard : T.card ≤ M * ((⌊2 * R⌋₊ + 1) * ((⌊12 / θ⌋₊ + 1) * (⌊12 / θ⌋₊ + 1))) := by
    calc T.card ≤ M * (T.image (fun a => IsCoreArithmeticExistsPred54 R θ (f a))).card := by
          refine Finset.card_le_mul_card_image T M fun c _ => hM _ (Finset.filter_subset _ _) ?_
          intro a ha b hb
          obtain ⟨h_step_hyp_25766, hac⟩ := Finset.mem_filter.mp ha
          obtain ⟨h_step_hyp_6868, hbc⟩ := Finset.mem_filter.mp hb
          exact norm_le_of_log_lem hθ (hT a h_step_hyp_25766).1 (hT a h_step_hyp_25766).2 (hT b h_step_hyp_6868).1 (hT b h_step_hyp_6868).2 (hac.trans hbc.symm)
      _ ≤ _ := Nat.mul_le_mul_left _ ((Finset.card_le_card h_step_hyp_6472).trans (by simp [Finset.card_product]))
  have hA : ((⌊2 * R⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * R := by
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * R by linarith)]
  have hB : ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) ≤ 13 / θ := by
    have h1 : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ]; linarith
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ 12 / θ by positivity)
    have e : 13 / θ = 12 / θ + 1 / θ := by ring
    linarith
  have hB0 : (0 : ℝ) ≤ ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (T.card : ℝ) ≤ M * (((⌊2 * R⌋₊ + 1 : ℕ) : ℝ) * (((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) * ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ))) := by
        exact_mod_cast hcard
    _ ≤ M * (3 * R * (13 / θ * (13 / θ))) := by gcongr
    _ = 169 * 3 * R / θ ^ 2 * M := by ring
    _ ≤ 10 ^ 4 * R / θ ^ 2 * M := by gcongr; norm_num

end Corollaries.CombinatoricsGraphNs610
