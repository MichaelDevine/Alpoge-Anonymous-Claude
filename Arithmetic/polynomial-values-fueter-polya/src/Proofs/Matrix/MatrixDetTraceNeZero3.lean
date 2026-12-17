module

public import Proofs.Matrix.MatrixDetTraceNe
public import Proofs.Matrix.MatrixDetTraceEqZero4
public import Proofs.Matrix.MatrixDetTraceEq24
public import Proofs.Matrix.MatrixDetTrace22
public import Proofs.Matrix.MatrixComplex15
public import Proofs.Matrix.MatrixDetTraceNeZero5
public import Proofs.Matrix.MatrixDetTraceEq21
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped UpperHalfPlane MatrixGroups

namespace AuxNs1262

private lemma zmod_ne_zero_lem {p : ℕ} {D : ℤ} (h0 : 0 < D) (hp : D < p) :
    (D : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  exact h0.ne' (Int.eq_zero_of_dvd_of_nonneg_of_lt h0.le hp h)

private lemma aux_le_lem_8624 {D x y L : ℤ} (hD : 0 < D) (h_step_46546 : D = x * y)
    (hx : 3 * x ^ 2 ≤ L) (hy : 3 * y ^ 2 ≤ L) : 3 * D ≤ L := by
  have h0 : 0 ≤ L := le_trans (by positivity) hx
  have h : (3 * D) ^ 2 ≤ L ^ 2 := by
    rw [h_step_46546]
    nlinarith [mul_le_mul hx hy (by positivity) h0]
  nlinarith

theorem matrix_le_of_det_zmod_lem {p : ℕ} (hp : p.Prime) {l : ℕ}
    (aux_sym_2101 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₁ : A₁.det = l) (hA₂ : A₂.det = l) (hs₁ : ∀ s : ℤ, A₁ ≠ s • 1) (hs₂ : ∀ s : ℤ, A₂ ≠ s • 1)
    {τ₁ τ₂ : ℍ} (hτ₁ : aux_sym_9908 A₁ τ₁ τ₁) (hτ₂ : aux_sym_9908 A₂ τ₂ τ₂)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (h_step_51863 : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, aux_sym_9908 X₀ τ₁ τ₂ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → AuxNs1222 ψ ((k : ℤ) • X₀) := by
  have := Fact.mk hp
  have hl : 1 ≤ l := by
    have h := hτ₁.1
    rw [hA₁] at h
    exact_mod_cast h
  have h_step_35672 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hp_eq : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  have h_step_55780 : 81 * l ^ 4 < p := by
    have h := pow_lt_pow_left₀ aux_sym_2101 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)
    rw [hp_eq] at h
    have e : (3 * (l : ℝ)) ^ 4 = 81 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * l ^ 4 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h'
  have aux_sym_8713 : ∀ k : ℕ, (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → 81 * k ^ 4 * l ^ 4 ≤ p := by
    intro k hk
    have h1 : (k : ℝ) * (3 * l) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := (le_div_iff₀ (by linarith)).mp hk
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    rw [hp_eq] at h2
    have e : ((k : ℝ) * (3 * l)) ^ 4 = 81 * (k : ℝ) ^ 4 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * k ^ 4 * l ^ 4 : ℕ) : ℝ) ≤ p := by push_cast; linarith
    exact_mod_cast h'
  have hl' : (1 : ℤ) ≤ l := by exact_mod_cast hl
  have h_step_29541 : 81 * (l : ℤ) ^ 4 < p := by exact_mod_cast h_step_55780
  have h_step_2231 : (l : ℤ) ≤ (l : ℤ) ^ 4 := le_self_pow₀ hl' (by norm_num)
  have h_step_48288 : (l : ℤ) ^ 2 ≤ (l : ℤ) ^ 4 := pow_le_pow_right₀ hl' (by norm_num)
  have h_step_851 : 16 * l ^ 2 < 3 * p := by
    have : 16 * (l : ℤ) ^ 2 < 3 * p := by linarith
    exact_mod_cast this
  have hd₁ := (det_trace_ne_zero_of_matrix_lem hs₁ hτ₁).2
  have hd₂ := (det_trace_ne_zero_of_matrix_lem hs₂ hτ₂).2
  rw [hA₁] at hd₁
  rw [hA₂] at hd₂
  have aux_sym_6778 : A₁.trace = A₂.trace := by
    have e1 : (ψ.adjugate * (ψ * A₁.map ((↑) : ℤ → ZMod p))).trace =
        ψ.det * (A₁.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul]
    have e2 : (ψ.adjugate * (A₂.map ((↑) : ℤ → ZMod p) * ψ)).trace =
        ψ.det * (A₂.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rw [h_step_51863, e2] at e1
    have aux_sym_3024 : ((A₁.trace : ℤ) : ZMod p) = A₂.trace := by
      have := mul_left_cancel₀ hψ e1
      simpa [Matrix.trace_fin_two] using this.symm
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp aux_sym_3024
    have hsq : (A₂.trace - A₁.trace) ^ 2 < (p : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (A₂.trace + A₁.trace),
        le_self_pow₀ (by linarith : (1 : ℤ) ≤ p) (by norm_num : 2 ≠ 0)]
    have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt_of_sq_lt_sq hsq (by positivity))
    linarith
  obtain ⟨g₁, hB₁, hc₁, h_step_25997⟩ := matrix_det_ne_zero_lem_36 hs₁ hτ₁
  obtain ⟨g₂, hB₂, hc₂, h_step_4105⟩ := matrix_det_ne_zero_lem_36 hs₂ hτ₂
  obtain ⟨B₁, h_step_20692⟩ : ∃ B, B = (g₁ : Matrix (Fin 2) (Fin 2) ℤ) * A₁ *
      ((g₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨B₂, h_step_40537⟩ : ∃ B, B = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * A₂ *
      ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨σ₁, h_step_13932⟩ : ∃ σ : ℍ, σ = g₁ • τ₁ := ⟨_, rfl⟩
  obtain ⟨σ₂, h_step_49230⟩ : ∃ σ : ℍ, σ = g₂ • τ₂ := ⟨_, rfl⟩
  rw [← h_step_20692, ← h_step_13932] at hB₁
  rw [← h_step_20692] at hc₁ h_step_25997
  rw [← h_step_40537, ← h_step_49230] at hB₂
  rw [← h_step_40537] at hc₂ h_step_4105
  rw [hA₁] at h_step_25997
  rw [hA₂] at h_step_4105
  have h_step_35165 : B₁.det = l := by
    rw [h_step_20692, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₁]
  have h_step_27156 : B₂.det = l := by
    rw [h_step_40537, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₂]
  have h_step_35246 : B₁.trace = A₁.trace := by
    rw [h_step_20692, Matrix.trace_mul_cycle, matrix_eq_lem_23, Matrix.one_mul]
  have h_step_42740 : B₂.trace = A₂.trace := by
    rw [h_step_40537, Matrix.trace_mul_cycle, matrix_eq_lem_23, Matrix.one_mul]
  have hG₁ : aux_sym_9908 (g₁ : Matrix (Fin 2) (Fin 2) ℤ) τ₁ σ₁ := by
    rw [h_step_13932]
    exact matrix_lem_116 g₁ τ₁
  have hH₂ : aux_sym_9908 ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) σ₂ τ₂ := by
    rw [h_step_49230]
    have h := matrix_lem_116 g₂⁻¹ (g₂ • τ₂)
    rwa [inv_smul_smul] at h
  have h_step_2731 : ∀ {M Y' : Matrix (Fin 2) (Fin 2) ℤ}, aux_sym_9908 Y' σ₁ σ₂ →
      Y' * B₁ = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * M *
        ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' →
      ∃ Y : Matrix (Fin 2) (Fin 2) ℤ, aux_sym_9908 Y τ₁ τ₂ ∧ Y * A₁ = M * Y ∧ Y.det = Y'.det := by
    intro M Y' hC hA
    refine ⟨((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' *
      (g₁ : Matrix (Fin 2) (Fin 2) ℤ), ?_,
      matrix_lem_63 g₁ g₂ (by rw [h_step_20692] at hA; exact hA), ?_⟩
    · rw [Matrix.mul_assoc]
      exact aux_sym_9908.mul hH₂ (aux_sym_9908.mul hC hG₁)
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
        Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
  have hq : ∀ {B : Matrix (Fin 2) (Fin 2) ℤ} {σ : ℍ}, aux_sym_9908 B σ σ →
      ((B 1 0 : ℂ) * σ + B 1 1) ^ 2 - ((B 0 0 : ℂ) + B 1 1) * ((B 1 0 : ℂ) * σ + B 1 1) +
        ((B 0 0 : ℂ) * B 1 1 - B 0 1 * B 1 0) = 0 := by
    intro B σ hB
    linear_combination (-(B 1 0 : ℂ)) * hB.2
  have h_step_7450 : B₁.trace = B₂.trace := h_step_35246.trans (aux_sym_6778.trans h_step_42740.symm)
  have h_step_25349 : (B₁ 0 0 : ℂ) + B₁ 1 1 = B₂ 0 0 + B₂ 1 1 := by
    have h := h_step_7450
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at h
    exact_mod_cast h
  have h_step_33330 : (B₁ 0 0 : ℂ) * B₁ 1 1 - B₁ 0 1 * B₁ 1 0 = B₂ 0 0 * B₂ 1 1 - B₂ 0 1 * B₂ 1 0 := by
    have h := h_step_35165.trans h_step_27156.symm
    rw [Matrix.det_fin_two, Matrix.det_fin_two] at h
    exact_mod_cast h
  have aux_sym_8200 : ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 - (B₂ 1 0 * σ₂ + B₂ 1 1)) *
      ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 + (B₂ 1 0 * σ₂ + B₂ 1 1) - (B₂ 0 0 + B₂ 1 1)) = 0 := by
    linear_combination hq hB₁ - hq hB₂ + ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1) * h_step_25349 - h_step_33330
  rcases mul_eq_zero.mp aux_sym_8200 with h | h
  ·
    have aux_sym_398 : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = B₂ 1 0 * σ₂ + B₂ 1 1 := by linear_combination h
    obtain ⟨Y', h_step_553, h_step_13094, h_step_3193⟩ :=
      matrix_det_eq_of_trace_lem (h_step_35165.trans h_step_27156.symm) h_step_7450 aux_sym_398 hc₁
    obtain ⟨Y, h_step_16762, h_step_20285, h_step_14067⟩ := h_step_2731 (M := A₂) h_step_13094 (by rw [← h_step_40537]; exact h_step_553)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [h_step_14067]
      exact aux_le_lem_8624 h_step_13094.1 h_step_3193 h_step_25997 h_step_4105
    obtain ⟨X₀, h_step_49842, ⟨c, -, hc⟩, h_step_44024⟩ :=
      matrix_det_ne_zero_of_trace_lem hp h_step_851 hA₁ hd₁ hτ₁ h_step_16762 h3 h_step_20285 hψ h_step_51863
    exact ⟨X₀, h_step_49842, fun k aux_sym_6640 hk =>
      of_matrix_det_lem_54 hp hl aux_sym_6640 (aux_sym_8713 k hk) h_step_49842.1 (Or.inr ⟨⟨c, hc⟩, h_step_44024⟩)⟩
  ·
    have aux_sym_398 : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = (B₂.adjugate 1 0 : ℂ) * σ₂ + B₂.adjugate 1 1 := by
      rw [Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination h
    have h_step_7980 : B₁.det = B₂.adjugate.det := by
      rw [Matrix.det_adjugate, Fintype.card_fin, h_step_35165, h_step_27156]
      norm_num
    have h_step_4972 : B₁.trace = B₂.adjugate.trace := by
      rw [h_step_7450, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
      simp [add_comm]
    obtain ⟨Y', h_step_553, h_step_13094, h_step_3193⟩ := matrix_det_eq_of_trace_lem h_step_7980 h_step_4972 aux_sym_398 hc₁
    obtain ⟨Y, h_step_16762, h_step_20285, h_step_14067⟩ := h_step_2731 (M := A₂.adjugate) h_step_13094
      (by rw [← matrix_lem_6, ← h_step_40537]; exact h_step_553)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [h_step_14067]
      refine aux_le_lem_8624 h_step_13094.1 h_step_3193 h_step_25997 ?_
      simpa [Matrix.adjugate_fin_two] using h_step_4105
    have h2 : (2 : ZMod p) ≠ 0 := by
      have : ((2 : ℤ) : ZMod p) ≠ 0 := zmod_ne_zero_lem (by norm_num) (by linarith)
      exact_mod_cast this
    have h_step_2202 : Y.map ((↑) : ℤ → ZMod p) * A₁.map ((↑) : ℤ → ZMod p) =
        ((A₂.map ((↑) : ℤ → ZMod p)).trace • 1 - A₂.map ((↑) : ℤ → ZMod p)) *
          Y.map ((↑) : ℤ → ZMod p) := by
      have e := congrArg (Int.castRingHom (ZMod p)).mapMatrix h_step_20285
      rw [map_mul, map_mul, RingHom.map_adjugate, matrix_trace_eq_lem_6] at e
      simpa using e
    have hB : (2 • A₂.map ((↑) : ℤ → ZMod p) -
        (A₂.map ((↑) : ℤ → ZMod p)).trace • 1).det ≠ 0 := by
      rw [matrix_det_eq_lem_106]
      have h_step_14768 : (A₂.map ((↑) : ℤ → ZMod p)).det = ((A₂.det : ℤ) : ZMod p) := by
        simp [Matrix.det_fin_two]
      have h_step_37980 : (A₂.map ((↑) : ℤ → ZMod p)).trace = ((A₂.trace : ℤ) : ZMod p) := by
        simp [Matrix.trace_fin_two]
      rw [h_step_14768, h_step_37980, hA₂]
      have := zmod_ne_zero_lem (p := p)
        (by linarith : 0 < 4 * (l : ℤ) - A₂.trace ^ 2) (by nlinarith [sq_nonneg A₂.trace])
      push_cast at this ⊢
      exact this
    have h_step_6597 := Matrix.matrix_trace_eq_zero_of_det_lem h2 hψ h_step_51863 h_step_2202 hB
    exact ⟨Y, h_step_16762, fun k aux_sym_6640 hk =>
      of_matrix_det_lem_54 hp hl aux_sym_6640 (aux_sym_8713 k hk) h_step_16762.1 (Or.inl ⟨h_step_6597, h3⟩)⟩

end AuxNs1262
