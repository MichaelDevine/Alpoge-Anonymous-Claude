import Proofs.MatrixLinear.AbelianHeightsNs264ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2974ArtinGalois14
import Proofs.AbelianHeights.HeightTransferConvexMeasureEq

namespace Arithmetic2.AbelianHeightsNs264

open MvPolynomial NumberField Height Module V.EffectiveForm HeightTransfer

theorem abelian_heights_prop_lem_692 (two : ArtinGaloisNs960) {G G₁ G' : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : Lift G₁ G') (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G)
    (core_arithmetic_eq_lem_18102 : PolynomialRingsNs70 G G₁) (core_arithmetic_eq_of_log_lem_2 : IsMvpolyPolyLogHeightExistsPred10 G) : IsMvpolyPolyLogHeightExistsPred54 G' := by
  intro g M E ρ hM hE fin matrix_linear_mem_of_mvpoly_poly_lem_134 F _ _ y hy
  set d := finrank ℚ F
  obtain ⟨s, X, a, b, hX, sp, free⟩ := core_arithmetic_eq_lem_18102 (g + d + 2) M F y (by omega) hy.1
  have top : G^[9] s ≤ G' (g + d) := b.trans (hL.le (hL.1.abelian_heights_le_lem_2 (i := 1) (hL.1.witt_subspace_le_lem_236 _)) (by norm_num))
  have up : ∀ i, s ≤ G^[i] s := fun i => hG.core_arithmetic_le_lem_262 i s
  have hz : X.x ∈ witt_subspace_eq_zero_lem E ρ X.K := ⟨X.one, fun P hP => by
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.2.2.2.2.1 X.artinGaloisDef_576 s _ X.x X.T P rfl hX
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hE P hP)) h
    exact free ⟨H, H₀, witt_subspace_prop_of_mvpoly_poly_lem_190 (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp (hy.2.1 P hP)⟩,
    fun h => hy.2.2 (sp _ h)⟩
  obtain ⟨m, hm, q, hq, sec⟩ : ∃ m ≤ G^[2] s, ContainsSpecialLinear X m := by
    rcases (by omega : X.n = 0 ∨ X.n = 1 ∨ 2 ≤ X.n) with n₀ | n₁ | n₂
    · exact ⟨0, Nat.zero_le _, 1, one_ne_zero, fun i O hO => absurd (X.convex_measure_eq_lem_86 n₀ O hO.1) hO.2.1⟩
    · obtain ⟨_⟩ : Nonempty (Unique (Fin X.n)) := n₁ ▸ ⟨inferInstance⟩
      obtain ⟨σ, φ, h₁, h₂, h₃, h₄⟩ := core_arithmetic_le_lem_1182 X two hz.2.2 fun L _ _ => (fin L).subset fun z h =>
        ⟨ArtinGaloisNs2974.matrix_lt_lem_42 h.1 X.one, fun P hP => h.1 P (hz.2.1 P hP), h.2⟩
      exact ⟨_, hG.tensor_liouville_le_lem_8 (i := 1) (le_trans (by omega) (up 1)) le_rfl,
        matrix_linear_prop_lem_2396 X witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.2.2.2.2.2.2.2 (by omega) hX h₁ h₂ h₃ h₄⟩
    · obtain ⟨m, hm, h⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 X n₂ hz
      exact ⟨m, hm.trans (le_trans (by omega) (up 2)), h⟩
  have one : 1 ≤ G^[2] s := le_trans (by omega) (up 2)
  have key := (core_arithmetic_eq_of_log_lem_2 (G^[2] s) M 1 (M + 1) m 0 (fun _ => 1) (fun _ => 0) MvPolynomial.X X q
    ⟨hG.log_le_lem_14 (i := 1) (le_trans (by omega) (up 1)) (le_trans (by omega) (up 1)),
      fun _ => ⟨isHomogeneous_one _ _, mvpoly_poly_eq_lem_34⟩, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 one (mvpoly_poly_inj_le_lem_8 i)⟩ (hX.mono (up 2)) hm
    ⟨0, by simp⟩ hq (fun i => by simpa only [aeval_X] using (sec i).matrix_linear_iff_lem_10) F y sp).resolve_left
    fun h => free (abelian_heights_prop_lem_178 (hG.up (hG.abelian_heights_le_lem_2 le_rfl) (by norm_num)) h)
  have hb : G (G^[2] s + d) ≤ G^[4] s := hG.abelian_heights_le_lem_2 (hG.log_le_lem_14 le_rfl (le_trans (by omega) (up 2)))
  have hb' : (G (G^[2] s + d) + G (G^[2] s + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast (hG.up (hG.log_le_lem_14 hb hb) (by norm_num)).trans top
  have hε : (1 / ((G^[2] s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast Nat.succ_le_succ one)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  have := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (polynomial_rings_le_lem_1688 F))
  rw [show count_2 (fun _ : Fin 1 => (1 : MvPolynomial (Fin (M + 1)) ℤ)) (fun _ => 0) y = 0 by simp [count_2]] at key
  simp only [aeval_X, Nat.cast_zero, zero_add, mul_zero] at key
  linarith

end Arithmetic2.AbelianHeightsNs264
