import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationMem4
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation31
import Proofs.NumberField.NumberFieldMvpolyPolyEq32

namespace aux_sym_5167.AuxNs3108

open MvPolynomial NumberField Height Module V.aux_sym_7037 AuxNs228

theorem aux_lem_31107 (two : AuxNs2243) {G G₁ G' : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : Lift G₁ G') (aux_sym_8186 : AuxNs32.AuxNs263 G)
    (aux_sym_7831 : AuxNs279 G G₁) (aux_sym_4057 : numberFieldMvpolyFinrankDef_23 G) : numberFieldMvpolyFinrankDef_109 G' := by
  intro g M E ρ hM hE fin aux_sym_7269 F _ _ y hy
  set d := finrank ℚ F
  obtain ⟨s, X, a, b, hX, sp, free⟩ := aux_sym_7831 (g + d + 2) M F y (by omega) hy.1
  have top : G^[9] s ≤ G' (g + d) := b.trans (hL.le (hL.1.aux_le_lem_6 (i := 1) (hL.1.aux_le_lem_2123 _)) (by norm_num))
  have up : ∀ i, s ≤ G^[i] s := fun i => hG.aux_sym_582 i s
  have hz : X.x ∈ aux_decl_108 E ρ X.K := ⟨X.one, fun P hP => by
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := aux_sym_8186.2.2.2.2.2.2.2.2.1 X.auxDef_4941 s _ X.x X.T P rfl hX
      (aux_sym_6714 (by omega) (hE P hP)) h
    exact free ⟨H, H₀, aux_sym_6714 (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp (hy.2.1 P hP)⟩,
    fun h => hy.2.2 (sp _ h)⟩
  obtain ⟨m, hm, q, hq, sec⟩ : ∃ m ≤ G^[2] s, aux_sym_6058 X m := by
    rcases (by omega : X.n = 0 ∨ X.n = 1 ∨ 2 ≤ X.n) with n₀ | n₁ | n₂
    · exact ⟨0, Nat.zero_le _, 1, one_ne_zero, fun i O hO => absurd (X.aux_eq_lem_163 n₀ O hO.1) hO.2.1⟩
    · obtain ⟨_⟩ : Nonempty (Unique (Fin X.n)) := n₁ ▸ ⟨inferInstance⟩
      obtain ⟨σ, φ, h₁, h₂, h₃, h₄⟩ := aux_lem_5438 X two hz.2.2 fun L _ _ => (fin L).subset fun z h =>
        ⟨AuxNs6495.aux_lem_6361 h.1 X.one, fun P hP => h.1 P (hz.2.1 P hP), h.2⟩
      exact ⟨_, hG.aux_sym_351 (i := 1) (le_trans (by omega) (up 1)) le_rfl,
        aux_lem_31003 X aux_sym_8186.2.2.2.2.2.2.2.2.2.2.2 (by omega) hX h₁ h₂ h₃ h₄⟩
    · obtain ⟨m, hm, h⟩ := aux_sym_7269 X n₂ hz
      exact ⟨m, hm.trans (le_trans (by omega) (up 2)), h⟩
  have one : 1 ≤ G^[2] s := le_trans (by omega) (up 2)
  have key := (aux_sym_4057 (G^[2] s) M 1 (M + 1) m 0 (fun _ => 1) (fun _ => 0) MvPolynomial.X X q
    ⟨hG.aux_sym_266 (i := 1) (le_trans (by omega) (up 1)) (le_trans (by omega) (up 1)),
      fun _ => ⟨isHomogeneous_one _ _, aux_sym_413⟩, fun i => aux_sym_6714 one (mvpoly_lem_226 i)⟩ (hX.mono (up 2)) hm
    ⟨0, by simp⟩ hq (fun i => by simpa only [aeval_X] using (sec i).aux_lem_157) F y sp).resolve_left
    fun h => free (aux_lem_7501 (hG.up (hG.aux_le_lem_6 le_rfl) (by norm_num)) h)
  have hb : G (G^[2] s + d) ≤ G^[4] s := hG.aux_le_lem_6 (hG.aux_sym_266 le_rfl (le_trans (by omega) (up 2)))
  have hb' : (G (G^[2] s + d) + G (G^[2] s + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast (hG.up (hG.aux_sym_266 hb hb) (by norm_num)).trans top
  have hε : (1 / ((G^[2] s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast Nat.succ_le_succ one)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  have := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (aux_le_lem_9288 F))
  rw [show aux_decl_297 (fun _ : Fin 1 => (1 : MvPolynomial (Fin (M + 1)) ℤ)) (fun _ => 0) y = 0 by simp [aux_decl_297]] at key
  simp only [aeval_X, Nat.cast_zero, zero_add, mul_zero] at key
  linarith

end aux_sym_5167.AuxNs3108
