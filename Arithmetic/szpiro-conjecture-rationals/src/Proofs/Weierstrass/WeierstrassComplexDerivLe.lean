module
public import Proofs.Weierstrass.WeierstrassMvpolyLinIndep

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem aux_le_lem_2973 {M N : ℕ} {s S : ℝ} (hM : 1 ≤ M) (hNM : N ∣ M)
    (hMN : M ∣ 2 ^ 12 * 3 ^ 3 * N) (hs : 0 ≤ s) (hsS : s ≤ S) :
    (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_dvd_iff] at hNM
    omega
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

theorem aux_lem_32378 : auxDef_11382 := by
  intro hU hE hF hC hL _ _ h_step_28045 h_step_48398 hMod
  refine ⟨fun δ hδ => ?_, fun r k δ hδ => ?_⟩
  · obtain ⟨C, hC'⟩ := h_step_28045 δ hδ
    refine ⟨C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ), fun W hΔ hW => ?_⟩
    obtain ⟨L, M, f, hD, -, hNM, hMN⟩ := exists_of_weierstrass_lem_8 hU hE hF hC hL hMod W hΔ hW
    obtain ⟨c, D, hc, hP, aux_sym_8921, h_step_19628⟩ := hC' W L M f hD
    refine ⟨L, M, f, c, D, hD, hNM, hMN, hc, hP, aux_sym_8921, ?_⟩
    have aux_sym_5406 := aux_le_lem_2973 (s := 2 + δ) hD.2.2.2.1 hNM hMN (by positivity) le_rfl
    have h_step_52482 : 0 < (M : ℝ) ^ (2 + δ) := rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    have aux_sym_9176 : 0 ≤ C := by
      by_contra h
      have hneg : C * (M : ℝ) ^ (2 + δ) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) h_step_52482
      linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    calc (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ) := h_step_19628
      _ ≤ C * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ) * (aux_sym_5228 W : ℝ) ^ (2 + δ)) :=
        mul_le_mul_of_nonneg_left aux_sym_5406 aux_sym_9176
      _ = C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ) * (aux_sym_5228 W : ℝ) ^ (2 + δ) := by ring
  · obtain ⟨C, hC'⟩ := h_step_48398 r k δ hδ
    refine ⟨C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ), fun W G θ hΔ hW hG hθ P hP => ?_⟩
    obtain ⟨L, M, f, hD, hfr, hNM, hMN⟩ := exists_of_weierstrass_lem_8 hU hE hF hC hL hMod W hΔ hW
    have hadm : AuxNs331 f G θ := hθ.elim (fun h => Or.inr ⟨h, hfr⟩) Or.inl
    have hB := hC' W L M f G θ hD hG hadm P hP
    have h_step_54337 : 0 ≤ θ := by
      rcases hθ with h | h
      · rw [h]; norm_num
      · rw [h.1]
    have h_step_37396 : θ ≤ 1 / 4 := by
      rcases hθ with h | h
      · rw [h]
      · rw [h.1]; norm_num
    have aux_sym_5406 := aux_le_lem_2973 (s := 1 / 2 + θ + δ) (S := 3 / 4 + δ) hD.2.2.2.1 hNM hMN
      (by linarith) (by linarith)
    have h_step_52482 : 0 < (M : ℝ) ^ (1 / 2 + θ + δ) :=
      rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    by_cases hCX : 0 ≤ C * (integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P)
    · calc ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2
          ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ) * integralWeierstrassDef (W.map (Int.castRingHom ℝ)) *
              aux_decl_123 (W.baseChange ℚ) P := hB
        _ = C * (integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P) *
              (M : ℝ) ^ (1 / 2 + θ + δ) := by ring
        _ ≤ C * (integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P) *
              (((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ) * (aux_sym_5228 W : ℝ) ^ (1 / 2 + θ + δ)) :=
          mul_le_mul_of_nonneg_left aux_sym_5406 hCX
        _ = C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ) * (aux_sym_5228 W : ℝ) ^ (1 / 2 + θ + δ) *
              integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P := by ring
    · exfalso
      have hQ : 0 ≤ ‖iteratedDeriv r G 1‖ / r.factorial *
          (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 := by positivity
      have hneg : C * (integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P) *
          (M : ℝ) ^ (1 / 2 + θ + δ) < 0 := mul_neg_of_neg_of_pos (not_le.mp hCX) h_step_52482
      have heq : C * (M : ℝ) ^ (1 / 2 + θ + δ) * integralWeierstrassDef (W.map (Int.castRingHom ℝ)) *
          aux_decl_123 (W.baseChange ℚ) P = C * (integralWeierstrassDef (W.map (Int.castRingHom ℝ)) *
            aux_decl_123 (W.baseChange ℚ) P) * (M : ℝ) ^ (1 / 2 + θ + δ) := by ring
      linarith

end AuxNs3019
