module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace95

public section

noncomputable section
namespace AuxNs3019.AuxNs3895

private def complexNormLogDef_8 (R : ℝ) (z : ℂ) : ℕ := ⌊Real.log ‖z‖ + R⌋₊

private def complexExpDef_11 (R θ : ℝ) (z : ℂ) : ℝ := θ * Real.exp (complexNormLogDef_8 R z - R) / 2

private def aux_sym_935 (R θ : ℝ) (z : ℂ) : ℕ × ℕ × ℕ :=
  (complexNormLogDef_8 R z, ⌊z.re / complexExpDef_11 R θ z + 6 / θ⌋₊, ⌊z.im / complexExpDef_11 R θ z + 6 / θ⌋₊)

private lemma norm_exp_le_of_complex_lem_48 {R : ℝ} {z : ℂ} (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    Real.exp (complexNormLogDef_8 R z - R) ≤ ‖z‖ ∧ ‖z‖ < 3 * Real.exp (complexNormLogDef_8 R z - R) ∧
      complexNormLogDef_8 R z ≤ ⌊2 * R⌋₊ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨h1, h2⟩ := abs_le.mp hR
  have h0 : 0 ≤ Real.log ‖z‖ + R := by linarith
  have hlo : (complexNormLogDef_8 R z : ℝ) ≤ Real.log ‖z‖ + R := Nat.floor_le h0
  have hhi : Real.log ‖z‖ + R < complexNormLogDef_8 R z + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_, Nat.floor_le_floor (by linarith)⟩
  · calc Real.exp (complexNormLogDef_8 R z - R) ≤ Real.exp (Real.log ‖z‖) := Real.exp_le_exp.mpr (by linarith)
      _ = ‖z‖ := Real.exp_log hn
  · calc ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log hn).symm
      _ < Real.exp (complexNormLogDef_8 R z - R + 1) := Real.exp_lt_exp.mpr (by linarith)
      _ = Real.exp (complexNormLogDef_8 R z - R) * Real.exp 1 := Real.exp_add _ _
      _ ≤ Real.exp (complexNormLogDef_8 R z - R) * 3 := by
          gcongr; exact Real.exp_one_lt_d9.le.trans (by norm_num)
      _ = 3 * Real.exp (complexNormLogDef_8 R z - R) := mul_comm _ _

private lemma aux_le_lem_2800 {θ E x : ℝ} (hθ : 0 < θ) (hE : 0 < E) (hx : |x| < 3 * E) :
    0 ≤ x / (θ * E / 2) + 6 / θ ∧ x / (θ * E / 2) + 6 / θ ≤ 12 / θ := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have key : x / (θ * E / 2) + 6 / θ = (2 * x + 6 * E) / (θ * E) := by field_simp
  rw [key]
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) hθ]
  nlinarith

private lemma aux_lt_lem_443 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊x⌋₊ = ⌊y⌋₊) :
    |x - y| < 1 := by
  have a1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have a2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have aux_sym_8407 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have aux_sym_6691 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have e : (⌊x⌋₊ : ℝ) = ⌊y⌋₊ := by rw [h]
  rw [abs_lt]
  constructor <;> linarith

private lemma aux_lt_lem_688 {s c x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x / s + c) (hy : 0 ≤ y / s + c)
    (h : ⌊x / s + c⌋₊ = ⌊y / s + c⌋₊) : |x - y| < s := by
  have := aux_lt_lem_443 hx hy h
  rw [show x / s + c - (y / s + c) = (x - y) / s by ring, abs_div, abs_of_pos hs, div_lt_one hs] at this
  exact this

private lemma le_of_complex_norm_lem_4 {R θ : ℝ} {z : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    (0 ≤ z.re / complexExpDef_11 R θ z + 6 / θ ∧ z.re / complexExpDef_11 R θ z + 6 / θ ≤ 12 / θ) ∧
      (0 ≤ z.im / complexExpDef_11 R θ z + 6 / θ ∧ z.im / complexExpDef_11 R θ z + 6 / θ ≤ 12 / θ) := by
  obtain ⟨-, h2, -⟩ := norm_exp_le_of_complex_lem_48 hz hR
  have hE := Real.exp_pos (complexNormLogDef_8 R z - R)
  exact ⟨aux_le_lem_2800 hθ hE ((Complex.abs_re_le_norm z).trans_lt h2),
    aux_le_lem_2800 hθ hE ((Complex.abs_im_le_norm z).trans_lt h2)⟩

private lemma norm_le_of_complex_log_lem {R θ : ℝ} {z w : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (h_step_27280 : |Real.log ‖z‖| ≤ R)
    (hw : w ≠ 0) (h_step_25227 : |Real.log ‖w‖| ≤ R) (h : aux_sym_935 R θ z = aux_sym_935 R θ w) : ‖z - w‖ ≤ θ * ‖z‖ := by
  simp only [aux_sym_935, Prod.mk.injEq] at h
  obtain ⟨hj, aux_sym_8919, aux_sym_6739⟩ := h
  have h_step_51285 : complexExpDef_11 R θ w = complexExpDef_11 R θ z := by simp only [complexExpDef_11, hj]
  rw [h_step_51285] at aux_sym_8919 aux_sym_6739
  obtain ⟨⟨aux_sym_10234, -⟩, hz2, -⟩ := le_of_complex_norm_lem_4 (R := R) hθ hz h_step_27280
  obtain ⟨⟨hw1, -⟩, aux_sym_5848, -⟩ := le_of_complex_norm_lem_4 (R := R) hθ hw h_step_25227
  rw [h_step_51285] at hw1 aux_sym_5848
  have hE := Real.exp_pos (complexNormLogDef_8 R z - R)
  have hs : 0 < complexExpDef_11 R θ z := by unfold complexExpDef_11; positivity
  have aux_sym_4624 := aux_lt_lem_688 hs aux_sym_10234 hw1 aux_sym_8919
  have dim := aux_lt_lem_688 hs hz2 aux_sym_5848 aux_sym_6739
  have aux_sym_8976 := (norm_exp_le_of_complex_lem_48 hz h_step_27280).1
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * complexExpDef_11 R θ z := by rw [Complex.sub_re, Complex.sub_im]; linarith
    _ = θ * Real.exp (complexNormLogDef_8 R z - R) := by unfold complexExpDef_11; ring
    _ ≤ θ * ‖z‖ := by gcongr

theorem aux_decl_89 : AuxNs66 := by
  intro α T f R θ M hR hθ h_step_37396 hT hM
  classical
  have h_step_5657 : T.image (fun a => aux_sym_935 R θ (f a)) ⊆
      Finset.range (⌊2 * R⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨aux_sym_8036, aux_sym_5417⟩ := hT a ha
    obtain ⟨⟨-, h1⟩, -, h2⟩ := le_of_complex_norm_lem_4 (R := R) hθ aux_sym_8036 aux_sym_5417
    simp only [aux_sym_935, Finset.mem_product, Finset.mem_range, Nat.lt_add_one_iff]
    exact ⟨(norm_exp_le_of_complex_lem_48 aux_sym_8036 aux_sym_5417).2.2, Nat.floor_le_floor h1, Nat.floor_le_floor h2⟩
  have hcard : T.card ≤ M * ((⌊2 * R⌋₊ + 1) * ((⌊12 / θ⌋₊ + 1) * (⌊12 / θ⌋₊ + 1))) := by
    calc T.card ≤ M * (T.image (fun a => aux_sym_935 R θ (f a))).card := by
          refine Finset.card_le_mul_card_image T M fun c _ => hM _ (Finset.filter_subset _ _) ?_
          intro a ha b hb
          obtain ⟨h_step_22780, hac⟩ := Finset.mem_filter.mp ha
          obtain ⟨h_step_6004, hbc⟩ := Finset.mem_filter.mp hb
          exact norm_le_of_complex_log_lem hθ (hT a h_step_22780).1 (hT a h_step_22780).2 (hT b h_step_6004).1 (hT b h_step_6004).2 (hac.trans hbc.symm)
      _ ≤ _ := Nat.mul_le_mul_left _ ((Finset.card_le_card h_step_5657).trans (by simp [Finset.card_product]))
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

end AuxNs3019.AuxNs3895
