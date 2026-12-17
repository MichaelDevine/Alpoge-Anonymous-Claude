module
public import Proofs.NumberField.NumberFieldMvpolyAlgHom15
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe10

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Module aux_sym_5167.V.aux_sym_7037

theorem aux_lem_24149 : auxDef_6648 := by
  intro Γ Γ' aux_sym_5952 hL g k _ _ θ r ι ι' _ ρ hρ ω G aux_sym_2720 aux_sym_446 h_step_15124 h_step_53332 K _ _ o ζ hgen σ hσ aux_sym_2965 F E _ _ _ _ _ _ _ _ N
  have hΓ : aux_sym_8606 Γ := aux_sym_5952.1
  have hr : r + 1 ≤ g := h_step_15124.2.2.2.1
  set d := finrank ℚ F with h_step_42880
  set aux_sym_10647 := (discr F).natAbs with h_step_33070
  have hd : d ≤ aux_sym_10647 := finrank_le_of_number_field_lem_11 F
  have h_step_30864 : 1 ≤ aux_sym_10647 := le_trans (Module.finrank_pos (R := ℚ) (M := F)) hd
  obtain ⟨s, hs, hon, hmem⟩ := finset_card_le_lem_30 hΓ G σ (a := Γ g) (hr.trans (hΓ.aux_sym_582 1 g)) F E
    (Γ g * d) (3 ^ (Γ g * N) * (3 * aux_sym_10647) ^ Γ (g + d))
  refine ⟨s, hs.trans ?_, hon, fun z P hP h_step_20619 hN => ?_⟩
  · set b := g + N + aux_sym_10647
    have hg : g ≤ Γ^[0] b := by show g ≤ b; omega
    have h1 : Γ g ≤ Γ^[1] b := hΓ.aux_le_lem_6 hg
    have h_step_42554 : Γ^[9] (Γ g) ≤ Γ^[10] b := hΓ.aux_le_lem_9759 9 h1
    have h3 : 3 ≤ Γ^[2] b := le_trans (by norm_num) (hΓ.aux_le_lem_4309 b)
    have hD : Γ g * d ≤ Γ^[2] b := hΓ.aux_sym_351 h1 (hΓ.up (show d ≤ Γ^[0] b by show d ≤ b; omega) (by norm_num))
    have h_step_26496 : Γ g * N ≤ Γ^[2] b := hΓ.aux_sym_351 h1 (hΓ.up (show N ≤ Γ^[0] b by show N ≤ b; omega) (by norm_num))
    have hp1 : 3 ^ (Γ g * N) ≤ Γ^[3] b := hΓ.aux_sym_32 h3 h_step_26496
    have h3D : 3 * aux_sym_10647 ≤ Γ^[3] b := hΓ.aux_sym_351 h3 (hΓ.up (show aux_sym_10647 ≤ Γ^[0] b by show aux_sym_10647 ≤ b; omega) (by norm_num))
    have hgd : Γ (g + d) ≤ Γ^[1] b := hΓ.aux_le_lem_6 (show g + d ≤ Γ^[0] b by show g + d ≤ b; omega)
    have hp2 : (3 * aux_sym_10647) ^ Γ (g + d) ≤ Γ^[4] b := hΓ.aux_sym_32 h3D (hΓ.up hgd (by norm_num))
    have hB : 3 ^ (Γ g * N) * (3 * aux_sym_10647) ^ Γ (g + d) ≤ Γ^[5] b := hΓ.aux_sym_351 (hΓ.up hp1 (by norm_num)) hp2
    have h_step_35767 : Γ g * d + 3 ^ (Γ g * N) * (3 * aux_sym_10647) ^ Γ (g + d) ≤ Γ^[6] b :=
      hΓ.aux_sym_266 (hΓ.up hD (by norm_num)) hB
    have hS := hΓ.aux_le_lem_9759 9 h_step_35767
    have aux_sym_5406 : Γ^[9] (Γ g * d + 3 ^ (Γ g * N) * (3 * aux_sym_10647) ^ Γ (g + d)) ^ (r + 1) ≤ Γ^[16] b :=
      hΓ.aux_sym_32 hS (hΓ.up (show r + 1 ≤ Γ^[0] b by show r + 1 ≤ b; omega) (by norm_num))
    exact (aux_sym_5952.lift (i := 0)).le (hΓ.aux_sym_351 (hΓ.up h_step_42554 (by norm_num)) aux_sym_5406) (by norm_num)
  · obtain ⟨H, Q, F', hF', y, hH, hQ, hPQ, h_step_270, aux_sym_8921, h_step_43670⟩ :=
      hL g k θ r ι ι' ρ hρ ω G aux_sym_2720 aux_sym_446 h_step_15124 h_step_53332 K o ζ hgen σ hσ aux_sym_2965 F E z P hP h_step_20619
    refine ⟨(Q, H), hmem H Q F' hF' y hH hQ h_step_270 ?_ ?_, hPQ⟩
    · rw [← Module.finrank_mul_finrank ℚ F F', mul_comm]
      exact Nat.mul_le_mul_right _ aux_sym_8921
    · refine le_of_number_field_log_lem y h_step_30864 (x := Γ g * ω.aux_sym_2182 z) ?_ ?_
      · have : (0 : ℝ) ≤ Γ g := Nat.cast_nonneg _
        push_cast
        exact mul_le_mul_of_nonneg_left hN this
      · have h2 : |(discr F : ℝ)| = (aux_sym_10647 : ℝ) := by
          rw [h_step_33070, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        simpa [auxDef_4561, h2] using h_step_43670

end AuxNs3019.AuxNs3294
