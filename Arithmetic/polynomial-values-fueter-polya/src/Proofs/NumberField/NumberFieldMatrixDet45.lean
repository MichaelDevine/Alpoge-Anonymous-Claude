module
public import Proofs.NumberField.NumberFieldValuationMatrix4
public import Proofs.NumberField.NumberFieldMatrixDet41

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma aux_lem_9719 (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : aux_sym_9908 g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have aux_sym_6739 := congrArg Complex.im h0
    have aux_sym_8919 := congrArg Complex.re h0
    simp at aux_sym_6739 aux_sym_8919
    have hc : g 1 0 = 0 := by
      rcases aux_sym_6739 with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using aux_sym_8919
    have aux_sym_6395 := g.2
    rw [Matrix.det_fin_two] at aux_sym_6395
    simp [hc, hd] at aux_sym_6395
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma of_matrix_lem_49 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (h : aux_sym_9908 X τ₁ τ₂) (k : ℤ)
    (aux_sym_6395 : 0 < (k • X).det) : aux_sym_9908 (k • X) τ₁ τ₂ := by
  refine ⟨aux_sym_6395, ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  linear_combination (k : ℂ) * h.2

private lemma matrix_finset_eq_of_zmod_lem {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : aux_sym_9908 X₀ τ₁ τ₂)
    (hk : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / 3 → AuxNs1222 ψ ((k : ℤ) • X₀)) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), s.card = ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ ∧ ∀ X ∈ s,
      AuxNs1222 ψ X ∧ aux_sym_9908 X τ₁ τ₂ ∧ -X ∉ s := by
  set n := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊
  have aux_sym_11025 : ∀ k ∈ Finset.Icc 1 n, AuxNs1222 ψ ((k : ℤ) • X₀) := by
    intro k h_step_3248
    rw [Finset.mem_Icc] at h_step_3248
    exact hk k h_step_3248.1 (le_trans (Nat.cast_le.2 h_step_3248.2) (Nat.floor_le (by positivity)))
  have h_step_54353 : ∀ k ∈ Finset.Icc 1 n, X₀ ≠ 0 := by
    intro k hk h0
    exact (aux_sym_11025 k hk).1 (by simp [h0])
  refine ⟨(Finset.Icc 1 n).image fun k : ℕ => (k : ℤ) • X₀, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro k hk k' _ e
    have := smul_left_injective ℤ (h_step_54353 k hk) e
    exact_mod_cast this
  · intro X hXs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hXs
    refine ⟨aux_sym_11025 k hk, of_matrix_lem_49 hX _ (aux_sym_11025 k hk).2.1, ?_⟩
    intro hm
    obtain ⟨k', hk', e⟩ := Finset.mem_image.1 hm
    have hsum : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, e, neg_add_cancel]
    rcases smul_eq_zero.1 hsum with h | h
    · rw [Finset.mem_Icc] at hk
      omega
    · exact h_step_54353 k hk h

end Helpers

theorem matrix_finset_eq_of_det_lem (h_step_35325 : matrixDetZmodDef_7) (h_step_9927 : matrixDetTraceDef_11)
    {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) (c : ℕ) {g₁ g₂ U₁ U₂ : SL(2, ℤ)}
    (hU₁ : U₁ • complexDef_102 c = complexDef_102 c) (hU₂ : U₂ • complexDef_102 c = complexDef_102 c)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (hM : ∀ s : ZMod p, (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p) ≠ s • 1)
    (h_step_6623 : matrixTraceZmodDef ψ ((g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p)) ((g₂ * U₂ * g₂⁻¹).1.map ((↑) : ℤ → ZMod p)))
    (hg : ψ * (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p) = (g₂ * U₂ * g₂⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ ∨ g₁ = g₂) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), s.card = ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ ∧ ∀ X ∈ s,
      AuxNs1222 ψ X ∧ aux_sym_9908 X (g₁ • complexDef_102 c) (g₂ • complexDef_102 c) ∧ -X ∉ s := by
  have h_step_24319 : (3 * ((1 : ℕ) : ℝ)) < (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Nat.cast_one, mul_one]
    have h_step_33405 : (81 : ℝ) < p := by exact_mod_cast (by omega : 81 < p)
    calc (3 : ℝ) = (81 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (81 : ℝ) = 3 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_lt_rpow (by norm_num) h_step_33405 (by norm_num)
  have hfix : ∀ g U : SL(2, ℤ), U • complexDef_102 c = complexDef_102 c →
      aux_sym_9908 (g * U * g⁻¹).1 (g • complexDef_102 c) (g • complexDef_102 c) := fun g U hU =>
    aux_lem_9719 _ (by rw [mul_smul, mul_smul, inv_smul_smul, hU])
  have aux_sym_6395 : ∀ g U : SL(2, ℤ), (g * U * g⁻¹).1.det = ((1 : ℕ) : ℤ) := fun g U => by
    rw [Nat.cast_one]
    exact Matrix.SpecialLinearGroup.det_coe _
  have aux_sym_5060 : ∀ s : ℤ, (s • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map ((↑) : ℤ → ZMod p) =
      (s : ZMod p) • 1 := by
    intro s
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have h_step_30156 : ∀ s : ℤ, (g₁ * U₁ * g₁⁻¹).1 ≠ s • 1 := by
    intro s hs
    apply hM s
    rw [hs, aux_sym_5060]
  have hdψ : IsUnit ψ.det := isUnit_iff_ne_zero.2 hψ
  by_cases h1 : ψ * (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p) =
      (g₂ * U₂ * g₂⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ
  ·
    have h_step_17146 : ∀ s : ℤ, (g₂ * U₂ * g₂⁻¹).1 ≠ s • 1 := by
      intro s hs
      apply hM s
      rw [hs, aux_sym_5060, Matrix.smul_mul, Matrix.one_mul] at h1
      calc (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p)
          = ψ⁻¹ * (ψ * (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p)) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdψ, Matrix.one_mul]
        _ = (s : ZMod p) • 1 := by rw [h1, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdψ]
    obtain ⟨X₀, h_step_36059, hk⟩ := h_step_35325 p 1 h_step_24319 _ _ (aux_sym_6395 g₁ U₁) (aux_sym_6395 g₂ U₂) h_step_30156 h_step_17146 _ _
      (hfix g₁ U₁ hU₁) (hfix g₂ U₂ hU₂) ψ hψ h1
    exact matrix_finset_eq_of_zmod_lem h_step_36059 fun k h_step_28776 h_step_10441 =>
      hk k h_step_28776 (by rwa [Nat.cast_one, mul_one])
  ·
    obtain ⟨h_step_24407, c', hc'⟩ := h_step_6623.resolve_left h1
    obtain rfl := hg.resolve_left h1
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0)
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    set T := (2 : ZMod p) • ψ - ψ.trace • 1 with hT
    have h_step_5607 : ψ = ((2 : ZMod p)⁻¹ * ψ.trace) • 1 + (2 : ZMod p)⁻¹ • T := by
      rw [hT, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h2, one_smul]
      abel
    have hc1 : c' ≠ 1 := by
      rintro rfl
      apply h1
      rw [← h_step_24407, h_step_5607, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hc', one_smul]
    have aux_sym_6778 : ((2 : ZMod p)⁻¹ • T).trace = 0 := by
      rw [hT]
      simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul]
      push_cast
      ring
    have aux_sym_5952 : (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p) * ((2 : ZMod p)⁻¹ • T) =
        c' • ((2 : ZMod p)⁻¹ • T * (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p)) := by
      rw [Matrix.mul_smul, hc', Matrix.smul_mul, smul_comm]
    obtain ⟨h_step_36059, hk⟩ := h_step_9927 p 1 h_step_24319 _ (aux_sym_6395 g₁ U₁) h_step_30156 _ (hfix g₁ U₁ hU₁) _ c' aux_sym_6778 hc1 aux_sym_5952
      ((2 : ZMod p)⁻¹ * ψ.trace)
    refine matrix_finset_eq_of_zmod_lem h_step_36059 fun k h_step_28776 h_step_10441 => ?_
    have := hk k h_step_28776 (by rwa [Nat.cast_one, mul_one])
    rwa [← h_step_5607] at this

end AuxNs3019
