module

public import Proofs.MatrixLinear.MatrixLinearNs458ZmodNeMatrix
public import Proofs.CoreArithmetic.CoreArithmeticEqPart48
public import Proofs.MatrixLinear.MatrixLinearNs458MatrixDetEq
public import Proofs.MatrixLinear.MatrixLinearNs458AbelianHeightsMatrix
public import Proofs.MatrixLinear.MatrixLinearNs458Mul
public import Proofs.MatrixLinear.MatrixLinearNs458ZmodNeZeroPart2
public import Proofs.MatrixLinear.MatrixLinearNs458MatrixEq164
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped UpperHalfPlane MatrixGroups

namespace MatrixLinearNs458

private lemma zmod_ne_zero_lem_18 {p : ℕ} {D : ℤ} (h0 : 0 < D) (hp : D < p) :
    (D : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  exact h0.ne' (Int.eq_zero_of_dvd_of_nonneg_of_lt h0.le hp h)

private lemma matrix_linear_le_lem_2020 {D x y L : ℤ} (hD : 0 < D) (h_step_hyp_52578 : D = x * y)
    (hx : 3 * x ^ 2 ≤ L) (hy : 3 * y ^ 2 ≤ L) : 3 * D ≤ L := by
  have h0 : 0 ≤ L := le_trans (by positivity) hx
  have h : (3 * D) ^ 2 ≤ L ^ 2 := by
    rw [h_step_hyp_52578]
    nlinarith [mul_le_mul hx hy (by positivity) h0]
  nlinarith

theorem matrix_prop_of_det_lem_4 {p : ℕ} (hp : p.Prime) {l : ℕ}
    (combinatorics_graph_ne_zero_lem_98 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₁ : A₁.det = l) (hA₂ : A₂.det = l) (hs₁ : ∀ s : ℤ, A₁ ≠ s • 1) (hs₂ : ∀ s : ℤ, A₂ ≠ s • 1)
    {τ₁ τ₂ : ℍ} (hτ₁ : CoreArithmeticNs3616 A₁ τ₁ τ₁) (hτ₂ : CoreArithmeticNs3616 A₂ τ₂ τ₂)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (h_step_hyp_58592 : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, CoreArithmeticNs3616 X₀ τ₁ τ₂ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → CombinatoricsGraphNs160 ψ ((k : ℤ) • X₀) := by
  have := Fact.mk hp
  have hl : 1 ≤ l := by
    have h := hτ₁.1
    rw [hA₁] at h
    exact_mod_cast h
  have h_eq_hyp_6198 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hp_eq : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  have h_lt_hyp_2286 : 81 * l ^ 4 < p := by
    have h := pow_lt_pow_left₀ combinatorics_graph_ne_zero_lem_98 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)
    rw [hp_eq] at h
    have e : (3 * (l : ℝ)) ^ 4 = 81 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * l ^ 4 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h'
  have abs_eq_lem_1206 : ∀ k : ℕ, (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → 81 * k ^ 4 * l ^ 4 ≤ p := by
    intro k hk
    have h1 : (k : ℝ) * (3 * l) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := (le_div_iff₀ (by linarith)).mp hk
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    rw [hp_eq] at h2
    have e : ((k : ℝ) * (3 * l)) ^ 4 = 81 * (k : ℝ) ^ 4 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * k ^ 4 * l ^ 4 : ℕ) : ℝ) ≤ p := by push_cast; linarith
    exact_mod_cast h'
  have hl' : (1 : ℤ) ≤ l := by exact_mod_cast hl
  have h_step_hyp_33552 : 81 * (l : ℤ) ^ 4 < p := by exact_mod_cast h_lt_hyp_2286
  have h_lt_hyp_74 : (l : ℤ) ≤ (l : ℤ) ^ 4 := le_self_pow₀ hl' (by norm_num)
  have h_step_hyp_54532 : (l : ℤ) ^ 2 ≤ (l : ℤ) ^ 4 := pow_le_pow_right₀ hl' (by norm_num)
  have h_lt_hyp_22 : 16 * l ^ 2 < 3 * p := by
    have : 16 * (l : ℤ) ^ 2 < 3 * p := by linarith
    exact_mod_cast this
  have hd₁ := (det_ne_zero_of_matrix_lem_36 hs₁ hτ₁).2
  have hd₂ := (det_ne_zero_of_matrix_lem_36 hs₂ hτ₂).2
  rw [hA₁] at hd₁
  rw [hA₂] at hd₂
  have matrix_linear_mem_lem_1702 : A₁.trace = A₂.trace := by
    have e1 : (ψ.adjugate * (ψ * A₁.map ((↑) : ℤ → ZMod p))).trace =
        ψ.det * (A₁.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul]
    have e2 : (ψ.adjugate * (A₂.map ((↑) : ℤ → ZMod p) * ψ)).trace =
        ψ.det * (A₂.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rw [h_step_hyp_58592, e2] at e1
    have absDef_164 : ((A₁.trace : ℤ) : ZMod p) = A₂.trace := by
      have := mul_left_cancel₀ hψ e1
      simpa [Matrix.trace_fin_two] using this.symm
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp absDef_164
    have hsq : (A₂.trace - A₁.trace) ^ 2 < (p : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (A₂.trace + A₁.trace),
        le_self_pow₀ (by linarith : (1 : ℤ) ≤ p) (by norm_num : 2 ≠ 0)]
    have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt_of_sq_lt_sq hsq (by positivity))
    linarith
  obtain ⟨g₁, hB₁, hc₁, h_step_hyp_29426⟩ := matrix_ne_zero_lem_50 hs₁ hτ₁
  obtain ⟨g₂, hB₂, hc₂, h_step_hyp_4676⟩ := matrix_ne_zero_lem_50 hs₂ hτ₂
  obtain ⟨B₁, h_step_hyp_23372⟩ : ∃ B, B = (g₁ : Matrix (Fin 2) (Fin 2) ℤ) * A₁ *
      ((g₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨B₂, h_step_hyp_45902⟩ : ∃ B, B = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * A₂ *
      ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨σ₁, h_step_hyp_15786⟩ : ∃ σ : ℍ, σ = g₁ • τ₁ := ⟨_, rfl⟩
  obtain ⟨σ₂, h_lt_hyp_2044⟩ : ∃ σ : ℍ, σ = g₂ • τ₂ := ⟨_, rfl⟩
  rw [← h_step_hyp_23372, ← h_step_hyp_15786] at hB₁
  rw [← h_step_hyp_23372] at hc₁ h_step_hyp_29426
  rw [← h_step_hyp_45902, ← h_lt_hyp_2044] at hB₂
  rw [← h_step_hyp_45902] at hc₂ h_step_hyp_4676
  rw [hA₁] at h_step_hyp_29426
  rw [hA₂] at h_step_hyp_4676
  have h_det_hyp_68 : B₁.det = l := by
    rw [h_step_hyp_23372, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₁]
  have h_det_hyp_54 : B₂.det = l := by
    rw [h_step_hyp_45902, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₂]
  have h_step_hyp_39930 : B₁.trace = A₁.trace := by
    rw [h_step_hyp_23372, Matrix.trace_mul_cycle, matrix_eq_lem_164, Matrix.one_mul]
  have h_step_hyp_48316 : B₂.trace = A₂.trace := by
    rw [h_step_hyp_45902, Matrix.trace_mul_cycle, matrix_eq_lem_164, Matrix.one_mul]
  have hG₁ : CoreArithmeticNs3616 (g₁ : Matrix (Fin 2) (Fin 2) ℤ) τ₁ σ₁ := by
    rw [h_step_hyp_15786]
    exact matrix_prop_lem_64 g₁ τ₁
  have hH₂ : CoreArithmeticNs3616 ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) σ₂ τ₂ := by
    rw [h_lt_hyp_2044]
    have h := matrix_prop_lem_64 g₂⁻¹ (g₂ • τ₂)
    rwa [inv_smul_smul] at h
  have h_exists_hyp_16 : ∀ {M Y' : Matrix (Fin 2) (Fin 2) ℤ}, CoreArithmeticNs3616 Y' σ₁ σ₂ →
      Y' * B₁ = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * M *
        ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' →
      ∃ Y : Matrix (Fin 2) (Fin 2) ℤ, CoreArithmeticNs3616 Y τ₁ τ₂ ∧ Y * A₁ = M * Y ∧ Y.det = Y'.det := by
    intro M Y' hC hA
    refine ⟨((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' *
      (g₁ : Matrix (Fin 2) (Fin 2) ℤ), ?_,
      matrix_eq_lem_1450 g₁ g₂ (by rw [h_step_hyp_23372] at hA; exact hA), ?_⟩
    · rw [Matrix.mul_assoc]
      exact CoreArithmeticNs3616.mul hH₂ (CoreArithmeticNs3616.mul hC hG₁)
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
        Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
  have hq : ∀ {B : Matrix (Fin 2) (Fin 2) ℤ} {σ : ℍ}, CoreArithmeticNs3616 B σ σ →
      ((B 1 0 : ℂ) * σ + B 1 1) ^ 2 - ((B 0 0 : ℂ) + B 1 1) * ((B 1 0 : ℂ) * σ + B 1 1) +
        ((B 0 0 : ℂ) * B 1 1 - B 0 1 * B 1 0) = 0 := by
    intro B σ hB
    linear_combination (-(B 1 0 : ℂ)) * hB.2
  have h_eq_hyp_1296 : B₁.trace = B₂.trace := h_step_hyp_39930.trans (matrix_linear_mem_lem_1702.trans h_step_hyp_48316.symm)
  have h_le_hyp_7070 : (B₁ 0 0 : ℂ) + B₁ 1 1 = B₂ 0 0 + B₂ 1 1 := by
    have h := h_eq_hyp_1296
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at h
    exact_mod_cast h
  have h_det_eq_hyp_12 : (B₁ 0 0 : ℂ) * B₁ 1 1 - B₁ 0 1 * B₁ 1 0 = B₂ 0 0 * B₂ 1 1 - B₂ 0 1 * B₂ 1 0 := by
    have h := h_det_hyp_68.trans h_det_hyp_54.symm
    rw [Matrix.det_fin_two, Matrix.det_fin_two] at h
    exact_mod_cast h
  have mvpoly_poly_tot_deg_le_lem_206 : ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 - (B₂ 1 0 * σ₂ + B₂ 1 1)) *
      ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 + (B₂ 1 0 * σ₂ + B₂ 1 1) - (B₂ 0 0 + B₂ 1 1)) = 0 := by
    linear_combination hq hB₁ - hq hB₂ + ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1) * h_le_hyp_7070 - h_det_eq_hyp_12
  rcases mul_eq_zero.mp mvpoly_poly_tot_deg_le_lem_206 with h | h
  ·
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = B₂ 1 0 * σ₂ + B₂ 1 1 := by linear_combination h
    obtain ⟨Y', h_step_hyp_680, h_step_hyp_14848, h_step_hyp_3636⟩ :=
      matrix_det_eq_lem_74 (h_det_hyp_68.trans h_det_hyp_54.symm) h_eq_hyp_1296 matrix_linear_eq_of_mvpoly_poly_lem_12 hc₁
    obtain ⟨Y, h_le_hyp_4622, h_mem_hyp_1628, h_det_hyp_30⟩ := h_exists_hyp_16 (M := A₂) h_step_hyp_14848 (by rw [← h_step_hyp_45902]; exact h_step_hyp_680)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [h_det_hyp_30]
      exact matrix_linear_le_lem_2020 h_step_hyp_14848.1 h_step_hyp_3636 h_step_hyp_29426 h_step_hyp_4676
    obtain ⟨X₀, h_step_hyp_56314, ⟨c, -, hc⟩, h_step_hyp_49726⟩ :=
      matrix_prop_of_det_lem hp h_lt_hyp_22 hA₁ hd₁ hτ₁ h_le_hyp_4622 h3 h_mem_hyp_1628 hψ h_step_hyp_58592
    exact ⟨X₀, h_step_hyp_56314, fun k schemes_curves_mem_lem_272 hk =>
      matrix_linear_prop_of_matrix_det_lem_80 hp hl schemes_curves_mem_lem_272 (abs_eq_lem_1206 k hk) h_step_hyp_56314.1 (Or.inr ⟨⟨c, hc⟩, h_step_hyp_49726⟩)⟩
  ·
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = (B₂.adjugate 1 0 : ℂ) * σ₂ + B₂.adjugate 1 1 := by
      rw [Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination h
    have h_det_hyp_16 : B₁.det = B₂.adjugate.det := by
      rw [Matrix.det_adjugate, Fintype.card_fin, h_det_hyp_68, h_det_hyp_54]
      norm_num
    have h_step_hyp_5684 : B₁.trace = B₂.adjugate.trace := by
      rw [h_eq_hyp_1296, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
      simp [add_comm]
    obtain ⟨Y', h_step_hyp_680, h_step_hyp_14848, h_step_hyp_3636⟩ := matrix_det_eq_lem_74 h_det_hyp_16 h_step_hyp_5684 matrix_linear_eq_of_mvpoly_poly_lem_12 hc₁
    obtain ⟨Y, h_le_hyp_4622, h_mem_hyp_1628, h_det_hyp_30⟩ := h_exists_hyp_16 (M := A₂.adjugate) h_step_hyp_14848
      (by rw [← matrix_eq_lem_148, ← h_step_hyp_45902]; exact h_step_hyp_680)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [h_det_hyp_30]
      refine matrix_linear_le_lem_2020 h_step_hyp_14848.1 h_step_hyp_3636 h_step_hyp_29426 ?_
      simpa [Matrix.adjugate_fin_two] using h_step_hyp_4676
    have h2 : (2 : ZMod p) ≠ 0 := by
      have : ((2 : ℤ) : ZMod p) ≠ 0 := zmod_ne_zero_lem_18 (by norm_num) (by linarith)
      exact_mod_cast this
    have h_step_hyp_2554 : Y.map ((↑) : ℤ → ZMod p) * A₁.map ((↑) : ℤ → ZMod p) =
        ((A₂.map ((↑) : ℤ → ZMod p)).trace • 1 - A₂.map ((↑) : ℤ → ZMod p)) *
          Y.map ((↑) : ℤ → ZMod p) := by
      have e := congrArg (Int.castRingHom (ZMod p)).mapMatrix h_mem_hyp_1628
      rw [map_mul, map_mul, RingHom.map_adjugate, matrix_eq_lem_2250] at e
      simpa using e
    have hB : (2 • A₂.map ((↑) : ℤ → ZMod p) -
        (A₂.map ((↑) : ℤ → ZMod p)).trace • 1).det ≠ 0 := by
      rw [matrix_det_eq_lem_326]
      have h_matrix_det_eq_hyp_2 : (A₂.map ((↑) : ℤ → ZMod p)).det = ((A₂.det : ℤ) : ZMod p) := by
        simp [Matrix.det_fin_two]
      have h_step_hyp_43002 : (A₂.map ((↑) : ℤ → ZMod p)).trace = ((A₂.trace : ℤ) : ZMod p) := by
        simp [Matrix.trace_fin_two]
      rw [h_matrix_det_eq_hyp_2, h_step_hyp_43002, hA₂]
      have := zmod_ne_zero_lem_18 (p := p)
        (by linarith : 0 < 4 * (l : ℤ) - A₂.trace ^ 2) (by nlinarith [sq_nonneg A₂.trace])
      push_cast at this ⊢
      exact this
    have h_step_hyp_7524 := Matrix.core_arithmetic_eq_zero_of_matrix_det_lem_2 h2 hψ h_step_hyp_58592 h_step_hyp_2554 hB
    exact ⟨Y, h_le_hyp_4622, fun k schemes_curves_mem_lem_272 hk =>
      matrix_linear_prop_of_matrix_det_lem_80 hp hl schemes_curves_mem_lem_272 (abs_eq_lem_1206 k hk) h_le_hyp_4622.1 (Or.inl ⟨h_step_hyp_7524, h3⟩)⟩

end MatrixLinearNs458
