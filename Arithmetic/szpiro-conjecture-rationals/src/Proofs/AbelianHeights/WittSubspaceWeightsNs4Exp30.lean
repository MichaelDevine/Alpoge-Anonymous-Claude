module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs338

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4

def expDef_30 (H : ℝ) : ℕ := ⌈Real.exp H⌉₊

def IsLogExpLePred2 (H : ℝ) (W : ℕ) : ℕ := ⌊Real.exp (H / W)⌋₊ + 1

theorem exp_le_of_log_lem_4 {y : ℝ} (hy : 0 < y) (h : Real.log y ≤ 0) : y ≤ 1 := by
  rw [← Real.exp_log hy]; exact Real.exp_le_one_iff.mpr h

theorem exp_le_lem_328 {t : ℝ} (ht : 0 ≤ t) : Real.exp t + 1 ≤ Real.exp (t + 1) := by
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  rw [Real.exp_add]; nlinarith

theorem log_exp_le_lem_118 {H : ℝ} (hH : 0 ≤ H) :
    1 ≤ expDef_30 H ∧ Real.exp H ≤ expDef_30 H ∧ Real.log (expDef_30 H) ≤ H + 1 := by
  have h1 : 1 ≤ Real.exp H := Real.one_le_exp hH
  have hle : Real.exp H ≤ expDef_30 H := Nat.le_ceil _
  have hlt : (expDef_30 H : ℝ) < Real.exp H + 1 := Nat.ceil_lt_add_one (Real.exp_pos H).le
  have hpos : (0 : ℝ) < expDef_30 H := by linarith
  refine ⟨by exact_mod_cast (by linarith : (1 : ℝ) ≤ expDef_30 H), hle, ?_⟩
  rw [Real.log_le_iff_le_exp hpos]
  linarith [exp_le_lem_328 hH]

theorem log_le_lem_182 {H : ℝ} {W : ℕ} (hH : 0 ≤ H) (hW : 0 < W) :
    2 ≤ IsLogExpLePred2 H W ∧ H / W < Real.log (IsLogExpLePred2 H W) ∧ Real.log (IsLogExpLePred2 H W) ≤ H / W + 1 := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have ht : 0 ≤ H / W := div_nonneg hH hW'.le
  have h1 : 1 ≤ Real.exp (H / W) := Real.one_le_exp ht
  have hfl : 1 ≤ ⌊Real.exp (H / W)⌋₊ := Nat.le_floor (by simpa using h1)
  have hlt : Real.exp (H / W) < IsLogExpLePred2 H W := by
    unfold IsLogExpLePred2; push_cast; exact Nat.lt_floor_add_one _
  have hle : (IsLogExpLePred2 H W : ℝ) ≤ Real.exp (H / W) + 1 := by
    unfold IsLogExpLePred2; push_cast; linarith [Nat.floor_le (Real.exp_pos (H / W)).le]
  have hpos : (0 : ℝ) < IsLogExpLePred2 H W := by linarith
  refine ⟨by unfold IsLogExpLePred2; omega, ?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt hpos]; exact hlt
  · rw [Real.log_le_iff_le_exp hpos]; linarith [exp_le_lem_328 ht]

theorem log_height_log_eq_lem_2 {N : ℕ} (hN : 1 ≤ N) :
    Height.logHeight₁ ((N : ℚ)⁻¹) = Real.log N := by
  rw [Height.logHeight₁_inv, Rat.logHeight₁_eq_log_max]
  simp [max_eq_left hN]

theorem norm_eq_lem_292 {L : Type} [Field L] (τ : L →+* ℂ) (N : ℕ) :
    ‖τ (((N : ℚ)⁻¹ : ℚ) : L)‖ = (N : ℝ)⁻¹ := by
  rw [map_ratCast]; simp

theorem log_norm_le_of_exp_lem {L : Type} [Field L] (τ : L →+* ℂ) {H : ℝ} {x y : L} (hxy : x * y = 1)
    (hx : ‖τ x‖ ≤ Real.exp H) (hy : ‖τ y‖ ≤ Real.exp H) :
    0 < ‖τ x‖ ∧ ‖τ y‖ = ‖τ x‖⁻¹ ∧ Real.log ‖τ x‖ ≤ H ∧ -Real.log ‖τ x‖ ≤ H := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  have hpos : 0 < ‖τ x‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr hx0)
  have mvpoly_poly_tot_deg_le_lem_206 : ‖τ x‖ * ‖τ y‖ = 1 := by rw [← norm_mul, ← map_mul, hxy, map_one, norm_one]
  have hinv : ‖τ y‖ = ‖τ x‖⁻¹ := eq_inv_of_mul_eq_one_right mvpoly_poly_tot_deg_le_lem_206
  refine ⟨hpos, hinv, (Real.log_le_iff_le_exp hpos).mpr hx, ?_⟩
  rw [← Real.log_inv, ← hinv]
  exact (Real.log_le_iff_le_exp (by rw [hinv]; positivity)).mpr hy

theorem abelian_heights_eq_lem_3096 : IsWittSubspaceEqPred504 := by
  intro hR Φ s W D₀ l L _ _ x inv ξ φ τ H hW hH hx
  obtain ⟨hN1, h_finrank_exp_le_hyp, h_step_hyp_28600⟩ := log_exp_le_lem_118 hH
  obtain ⟨hM2, h_le_hyp_3390, h_step_hyp_39898⟩ := log_le_lem_182 hH hW
  have h_le_hyp_1950 : (0 : ℝ) < expDef_30 H := by exact_mod_cast (by omega : 0 < expDef_30 H)
  have h_lt_hyp_2154 : (0 : ℝ) < IsLogExpLePred2 H W := by exact_mod_cast (by omega : 0 < IsLogExpLePred2 H W)
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have val_fld_4140 : H < W * Real.log (IsLogExpLePred2 H W) := by
    have := (div_lt_iff₀ hWr).mp h_le_hyp_3390; linarith
  have h_le_hyp_8184 : H / W ≤ H := div_le_self hH (by exact_mod_cast hW)
  have hb := fun a => log_norm_le_of_exp_lem τ (hx a).1 (hx a).2 (hx (inv a)).2
  choose e he using fun i => hR (-Real.log ‖τ (x (ξ i))‖) (Real.log (IsLogExpLePred2 H W)) H W hW
    (abs_le.mpr ⟨by linarith [(hb (ξ i)).2.2.1], by linarith [(hb (ξ i)).2.2.2]⟩) val_fld_4140
  have key : ∀ (k : ℤ) (z : L), ‖τ ((((IsLogExpLePred2 H W : ℚ)⁻¹ : ℚ) : L) ^ k * z)‖ =
      ((IsLogExpLePred2 H W : ℝ)⁻¹) ^ k * ‖τ z‖ := by
    intro k z; rw [map_mul, map_zpow₀, norm_mul, norm_zpow, norm_eq_lem_292]
  have h_step_hyp_62388 : ∀ (k : ℤ) (t : ℝ), 0 < t →
      Real.log (((IsLogExpLePred2 H W : ℝ)⁻¹) ^ k * t) = -(k * Real.log (IsLogExpLePred2 H W)) + Real.log t := by
    intro k t ht
    rw [Real.log_mul (by positivity) ht.ne', Real.log_zpow, Real.log_inv]; ring
  refine ⟨(IsLogExpLePred2 H W : ℚ)⁻¹, (expDef_30 H : ℚ)⁻¹, e, by positivity, by positivity, ?_, ?_,
    fun i => (he i).1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [log_height_log_eq_lem_2 (by omega)]; linarith
  · rw [log_height_log_eq_lem_2 hN1]; linarith
  · intro a
    rw [map_mul, norm_mul, norm_eq_lem_292, inv_mul_le_iff₀ h_le_hyp_1950, mul_one]
    exact (hx a).2.trans h_finrank_exp_le_hyp
  · rw [norm_eq_lem_292]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hN1)
  · rw [norm_eq_lem_292]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ IsLogExpLePred2 H W))
  · intro i
    obtain ⟨hpos, hinv, -, -⟩ := hb (ξ i)
    obtain ⟨-, h1, h2⟩ := he i
    constructor
    · rw [key]
      apply exp_le_of_log_lem_4 (by rw [hinv]; positivity)
      rw [h_step_hyp_62388 _ _ (by rw [hinv]; positivity), hinv, Real.log_inv]
      push_cast; linarith
    · rw [mul_comm, key]
      apply exp_le_of_log_lem_4 (by positivity)
      rw [h_step_hyp_62388 _ _ hpos]
      push_cast; linarith
  · obtain ⟨hpos, -, -, -⟩ := hb φ
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, norm_div, norm_mul, norm_pow, norm_pow, norm_pow,
      norm_eq_lem_292, norm_eq_lem_292,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv]
    have h1 : (D₀ : ℝ) * Real.log (expDef_30 H) ≤ D₀ * (H + 1) :=
      mul_le_mul_of_nonneg_left h_step_hyp_28600 (Nat.cast_nonneg _)
    have h2 : (W : ℝ) * Real.log (IsLogExpLePred2 H W) ≤ H + W := by
      have := mul_le_mul_of_nonneg_left h_step_hyp_39898 hWr.le
      rwa [mul_add, mul_div_cancel₀ _ hWr.ne', mul_one] at this
    linarith

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
