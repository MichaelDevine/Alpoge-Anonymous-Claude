module
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem aux_le_lem_2973 {M N : ℕ} {s S : ℝ} (hM : 1 ≤ M) (hNM : N ∣ M)
    (hMN : M ∣ 2 ^ 12 * 3 ^ 3 * N) (hs : 0 ≤ s) (hsS : s ≤ S) :
    (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, zero_dvd_iff] at hNM
      omega
    · exact h
  have hle : M ≤ 2 ^ 12 * 3 ^ 3 * N := Nat.le_of_dvd (by positivity) hMN
  have h_step_117 : (M : ℝ) ≤ (2 : ℝ) ^ 12 * 3 ^ 3 * N := by exact_mod_cast hle
  calc (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3 * N) ^ s := rpow_le_rpow (Nat.cast_nonneg _) h_step_117 hs
    _ = ((2 : ℝ) ^ 12 * 3 ^ 3) ^ s * (N : ℝ) ^ s := mul_rpow (by positivity) (Nat.cast_nonneg _)
    _ ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) hsS)
        (rpow_nonneg (Nat.cast_nonneg _) _)

private theorem exists_of_weierstrass_lem_8 (hU : weierstrassComplexDef_31) (hE : AuxNs1978)
    (hF : auxDef_12913) (hC : weierstrassDef_51) (hL : weierstrassDef_57) (hMod : weierstrassDef_50)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimalInternal W) :
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2), weierstrassComplexDef_33 W L f ∧
      complexDef_604 f ∧ aux_sym_5228 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * aux_sym_5228 W := by
  have h_step_33178 : (W.baseChange ℚ).Δ ≠ 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using hΔ
  have h_step_29128 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.map_Δ] using hΔ
  obtain ⟨M, f, hM, hf, hfr⟩ := hMod _ h_step_33178
  obtain ⟨L, h_step_27805⟩ := hU _ h_step_29128
  have ha := hE W hΔ hW
  have h_step_26215 := hF M f _ hM hf (by rw [ha.2.1]; exact one_ne_zero) hfr
  exact ⟨L, M, f, ⟨hΔ, hW, h_step_27805, hM, hf⟩, hfr, hC W M f _ hΔ ha hf, hL W _ M hΔ ha h_step_26215⟩

private theorem aux_le_lem_207 (n : ℕ) : 0 ≤ 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem aux_lem_15242 : auxDef_9243 := by
  intro D S hU hE hF hC hL h_step_28045 h_step_48398 hMod
  refine ⟨fun n W hΔ hW => ?_, fun r k n W G θ hΔ hW hG hθ P hP => ?_⟩
  · obtain ⟨-, hδ1⟩ := aux_le_lem_207 n
    obtain ⟨L, M, f, hD, -, hNM, hMN⟩ := exists_of_weierstrass_lem_8 hU hE hF hC hL hMod W hΔ hW
    obtain ⟨c, d, hc, hP, aux_sym_8921, h_step_19628⟩ := h_step_28045 n W L M f hD
    refine ⟨L, M, f, c, d, hD, hNM, hMN, hc, hP, aux_sym_8921, ?_⟩
    have aux_sym_5406 := aux_le_lem_2973 (s := 2 + 1 / ((n : ℝ) + 1)) (S := 3) hD.2.2.2.1 hNM hMN
      (by positivity) (by linarith)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast] at aux_sym_5406
    have hD0 : (0 : ℝ) ≤ D n := Nat.cast_nonneg _
    calc (d : ℝ) ≤ D n * (M : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)) := h_step_19628
      _ ≤ D n * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ 3 *
            (aux_sym_5228 W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left aux_sym_5406 hD0
      _ = (auxDef_10846 D n : ℝ) *
            (aux_sym_5228 W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)) := by
        simp only [auxDef_10846]
        push_cast
        ring
  · obtain ⟨aux_sym_6035, hδ1⟩ := aux_le_lem_207 n
    obtain ⟨L, M, f, hD, hfr, hNM, hMN⟩ := exists_of_weierstrass_lem_8 hU hE hF hC hL hMod W hΔ hW
    have hadm : AuxNs331 f G θ := hθ.elim (fun h => Or.inr ⟨h, hfr⟩) Or.inl
    have hB := h_step_48398 r k n W L M f G θ hD hG hadm P hP
    have h_step_54337 : 0 ≤ θ := by
      rcases hθ with h | h
      · rw [h]; norm_num
      · rw [h.1]
    have h_step_37396 : θ ≤ 1 / 4 := by
      rcases hθ with h | h
      · rw [h]
      · rw [h.1]; norm_num
    set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
    have aux_sym_5406 := aux_le_lem_2973 (s := 1 / 2 + θ + δ) (S := 2) hD.2.2.2.1 hNM hMN
      (by linarith) (by linarith)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast] at aux_sym_5406
    have h_step_52482 : 0 < (M : ℝ) ^ (1 / 2 + θ + δ) :=
      rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    have hQ : 0 ≤ ‖iteratedDeriv r G 1‖ / r.factorial *
        (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 := by positivity
    set X : ℝ := integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P with hX
    have hconst : (auxDef_13845 S r k n : ℝ) = S r k n * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 := by
      simp only [auxDef_13845]
      push_cast
      ring
    rw [hconst]
    by_cases hCX : 0 ≤ (S r k n : ℝ) * X
    · calc ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2
          ≤ S r k n * (M : ℝ) ^ (1 / 2 + θ + δ) * integralWeierstrassDef (W.map (Int.castRingHom ℝ)) *
              aux_decl_123 (W.baseChange ℚ) P := hB
        _ = S r k n * X * (M : ℝ) ^ (1 / 2 + θ + δ) := by rw [hX]; ring
        _ ≤ S r k n * X * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 * (aux_sym_5228 W : ℝ) ^ (1 / 2 + θ + δ)) :=
          mul_le_mul_of_nonneg_left aux_sym_5406 hCX
        _ = S r k n * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 * (aux_sym_5228 W : ℝ) ^ (1 / 2 + θ + δ) *
              integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P := by
          rw [hX]; ring
    · exfalso
      have hneg : (S r k n : ℝ) * X * (M : ℝ) ^ (1 / 2 + θ + δ) < 0 :=
        mul_neg_of_neg_of_pos (not_le.mp hCX) h_step_52482
      have heq : (S r k n : ℝ) * (M : ℝ) ^ (1 / 2 + θ + δ) *
          integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P =
            S r k n * X * (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [hX]; ring
      linarith

end AuxNs3019
