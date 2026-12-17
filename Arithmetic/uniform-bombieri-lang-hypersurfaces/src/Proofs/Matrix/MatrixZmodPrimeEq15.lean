module
public import Proofs.Weierstrass.WeierstrassMatrixLinIndep2

public section

namespace AuxNs3019.AuxNs6114.AuxNs3489

open aux_sym_4157 Real Module Matrix Complex
open scoped Classical

namespace AuxNs4743

theorem eq_of_zmod_prime_lem_28 {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (w : Fin 2 → ZMod p) :
    matrixZmodDef_41 (c • w) = matrixZmodDef_41 w := by
  ext a
  change (∃ s : ZMod p, (c • w) ᵥ* a = s • (c • w)) ↔ ∃ s : ZMod p, w ᵥ* a = s • w
  simp only [Matrix.smul_vecMul]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have h := congrArg (fun v => c⁻¹ • v) hs
    simpa [smul_smul, smul_comm s c, ← mul_assoc, inv_mul_cancel₀ hc] using h
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [hs, smul_comm]⟩

theorem zmod_eq_lem_234 (p : ℕ) :
    (fun i => (((![1, 0] : Fin 2 → ℤ) i : ℤ) : ZMod p)) = zmodDef_9 p := by
  funext i
  fin_cases i <;> simp [zmodDef_9]

theorem aux_le_lem_4709 (q P d : ℝ) (hq : 2 ≤ q) (hP : 0 ≤ P) (hd : 5 * P ≤ d) :
    q ^ 4 * (180 * P) ^ 2 ≤ 10 ^ 4 * (q - 1) * q ^ 3 * d ^ 2 := by
  have h5 : (5 * P) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  have hq3 : 0 ≤ q ^ 3 := by positivity
  have hP2 : 0 ≤ q ^ 3 * P ^ 2 := by positivity
  have key : q ^ 3 * P ^ 2 * (32400 * q) ≤ q ^ 3 * P ^ 2 * (250000 * (q - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hP2
  calc q ^ 4 * (180 * P) ^ 2 = q ^ 3 * P ^ 2 * (32400 * q) := by ring
    _ ≤ q ^ 3 * P ^ 2 * (250000 * (q - 1)) := key
    _ = 10 ^ 4 * (q - 1) * q ^ 3 * (5 * P) ^ 2 := by ring
    _ ≤ 10 ^ 4 * (q - 1) * q ^ 3 * d ^ 2 :=
      mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hq3)

end AuxNs4743

open AuxNs4743 in
theorem aux_lem_21820 : auxDef_10753 := by
  intro hC hF hD p _ Λ ν hp hΛ hν h_step_54498
  have hp3 : 3 ≤ p := le_trans (by norm_num) hp
  have hoff : ∀ t : ZMod p, zmodDef_9 p ≠ t • ν := by
    intro t ht
    have aux_sym_9449 : t ≠ 0 := by
      rintro rfl
      have h0 := congrFun ht 0
      simp [zmodDef_9] at h0
    have hμ := h_step_54498 ![1, 0] (by
        rw [zmod_eq_lem_234]
        intro h
        have h0 := congrFun h 0
        simp [zmodDef_9] at h0)
      (by rw [zmod_eq_lem_234, ht, eq_of_zmod_prime_lem_28 t aux_sym_9449])
    simp at hμ
    omega
  obtain ⟨S, x, hcard, h0, aux_sym_1264, hmul, hdisj, hdiag⟩ := hF p ν hp3 hν hoff
  have hδ := hD p Λ ν hp hΛ hν h_step_54498
  refine hC p Λ (matrixZmodDef_41 ν) (ZMod p)ˣ S x (weierstrassZmodComplexDef_3 Λ (zmodFinsetDef_8 (zmodDef_9 p) ν)) hΛ h0 aux_sym_1264 hmul
    hdisj (fun i => by rw [hdiag i]) ?_
  rw [hcard, ZMod.card_units]
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp3
  push_cast [Nat.cast_sub hp1]
  have hq : (2 : ℝ) ≤ p := by exact_mod_cast le_trans (by norm_num) hp3
  have hP : (0 : ℝ) ≤ (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by positivity
  have h5 : 5 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) ≤ ‖weierstrassZmodComplexDef_3 Λ (zmodFinsetDef_8 (zmodDef_9 p) ν)‖ := by
    rw [← mul_div_assoc]; exact hδ
  have := aux_le_lem_4709 (p : ℝ) _ _ hq hP h5
  rw [mul_div_assoc]
  linarith

end AuxNs3019.AuxNs6114.AuxNs3489
