import Proofs.ArtinGalois.BrodyClosedSchemeExists
import Proofs.AbelianHeights.HeightTransferConvexMeasureEq
import Proofs.AbelianHeights.HeightTransferCoreArithmeticEq

namespace Arithmetic2.Brody

open MvPolynomial NumberField Height Module V.EffectiveForm HeightTransfer

def ContainsSpecialLinear (G : ℕ → ℕ) (Q : ∀ {M r : ℕ}, ℕ → ConvexMeasureIncNs M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : ConvexMeasureIncNs M), g ≤ s → Data2 s B e ![] →
    X.PolynomialRingsNs10 s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ a ≤ G s, X.PolynomialRingsNs966 B a 0 X.x

theorem matrix_linear_eq_lem_2356 {G G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → ConvexMeasureIncNs M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hL : Lift G G') (norm_abs_exists_of_card_lem : IsMvpolyPolyEqPred) (abs_sum_le_of_matrix_det_lem : IsMvpolyPolyExistsPred124 G)
    (many : ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : ConvexMeasureIncNs M), g ≤ s →
      Data2 s B e ![] → X.PolynomialRingsNs10 s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ v ≤ G^[4] s, IsClosedSchemeExistsPred X B v) :
    ContainsSpecialLinear G' Q := by
  intro g s M r B e X subsetLogPrice hd hX ne pos hQ
  obtain ⟨v, core_arithmetic_eq_lem_15176, hm⟩ := many g s M r B e X subsetLogPrice hd hX ne pos hQ
  refine ⟨_, ?_, norm_abs_exists_of_card_lem M r _ v B X hm (abs_sum_le_of_matrix_det_lem s M r B e X hd hX ne)⟩
  have hG := hL.1
  have hM := hd.1
  have hn := X.abs_le_lem_20
  have two : s + 2 ≤ G^[1] s := hG.witt_subspace_le_lem_236 s
  have four : 2 * s + 4 ≤ G^[2] s := le_trans (by omega) (hG.log_le_lem_14 two two)
  have a : (M + 1) * G s ≤ G^[2] s := hG.tensor_liouville_le_lem_8 (le_trans (by omega) two) le_rfl
  have b : 3 ^ X.n ≤ G^[3] s := hG.artin_galois_le_of_nat_deg_lem (le_trans (by omega) four) (le_trans (by omega) four)
  have c := hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 (hG.up a (by norm_num)) core_arithmetic_eq_lem_15176) (hG.up b (by norm_num))
  have d := hG.log_le_lem_14 c (hG.up (show 1 ≤ G^[1] s by omega) (by norm_num))
  exact hL.le (hG.tensor_liouville_le_lem_8 (hG.up (show 2 ≤ G^[1] s by omega) (by norm_num))
    (hG.artin_galois_le_of_nat_deg_lem (hG.up (show 2 * M + 3 ≤ G^[2] s by omega) (by norm_num)) d)) (by norm_num)

theorem abelian_heights_prop_of_mvpoly_poly_lem_16 {G G₁ G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → ConvexMeasureIncNs M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hG : CoreArithmeticNs3170 G) (hL : Lift G₁ G') (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (core_arithmetic_eq_lem_18102 : HeightTransfer.PolynomialRingsNs70 G G₁) (core_arithmetic_eq_of_log_lem_2 : IsMvpolyPolyLogHeightExistsPred4 G)
    (matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear G Q) : IsMvpolyPolyLogHeightExistsPred20 G' Q := by
  intro g M r B e hd F _ _ y hy ne hyp
  set d := finrank ℚ F
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := core_arithmetic_eq_lem_18102 (2 * g + d + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : G^[9] s ≤ G' (g + d) := by
    have two : g + d + 2 ≤ G₁^[1] (g + d) := h₁.witt_subspace_le_lem_236 _
    exact b.trans (hL.le (h₁.abelian_heights_le_lem_2 (le_trans (by omega) (h₁.log_le_lem_14 two two))) (by norm_num))
  have hc := discr_log_abs_le_lem_14 (B := B) (e := e) y
  have hh := logHeight_nonneg y
  have subsetLogPrice : g ≤ s := by omega
  have ne' : ∃ j, aeval X.x (B j) ≠ 0 := ne.imp fun l hl h => hl (sp _ h)
  have two : s + 2 ≤ G s := hG.witt_subspace_le_lem_236 s
  obtain ⟨m, hm, artin_galois_eq_lem_2630⟩ : ∃ m ≤ G s, X.PolynomialRingsNs966 B m 0 X.x := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨0, Nat.zero_le _, 1, 1, one_pos, one_ne_zero, fun i O _ hO => absurd (X.convex_measure_eq_lem_86 n₀ O hO.1) hO.2.1⟩
    refine matrix_linear_mem_of_mvpoly_poly_lem_134 g s M r B e X subsetLogPrice ⟨by omega, fun j => ⟨(hd.2.1 j).1, witt_subspace_prop_of_mvpoly_poly_lem_190 subsetLogPrice (hd.2.1 j).2⟩, (·.elim0)⟩ hX ne' n₀
      (hyp X n₀ sp fun ρ hρ zero => ?_)
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.2.2.2.2.1 X.artinGaloisDef_576 s _ X.x X.T ρ rfl hX (witt_subspace_prop_of_mvpoly_poly_lem_190 subsetLogPrice hρ) h
    exact free ⟨H, H₀, witt_subspace_prop_of_mvpoly_poly_lem_190 (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp zero⟩
  have hb : G (G s + d) ≤ G^[3] s := hG.abelian_heights_le_lem_2 (hG.log_le_lem_14 (i := 1) le_rfl (show d ≤ G s by omega))
  have key := (core_arithmetic_eq_of_log_lem_2 (G s) M r (M + 1) m 0 B e MvPolynomial.X X ⟨by omega,
    fun j => ⟨(hd.2.1 j).1, witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hd.2.1 j).2⟩, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_inj_le_lem_8 i)⟩
    (hX.mono (by omega)) hm ne' (by simpa using artin_galois_eq_lem_2630.abelian_heights_eq_lem_580) F y sp).resolve_left
    fun h => free (abelian_heights_prop_lem_178 (hG.up hb (by norm_num)) h)
  simp only [aeval_X, Nat.cast_zero, zero_add] at key
  have t₁ : G (G s + d) + G (G s + d) ≤ G' (g + d) := (hG.up (hG.log_le_lem_14 hb hb) (by norm_num)).trans top
  have t₂ : G s + d + 2 ≤ G (G s + d) := hG.witt_subspace_le_lem_236 _
  have r₁ : 2 * (G (G s + d) : ℝ) ≤ G' (g + d) := by exact_mod_cast (two_mul _).trans_le t₁
  have r₂ : 2 * ((m : ℝ) + 1) ≤ G' (g + d) := by exact_mod_cast (by omega : 2 * (m + 1) ≤ G' (g + d))
  have det_eq_lem_278 : (1 / ((G s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ G s + 1))
  change logHeight y ≤ _ at key
  nlinarith [mul_le_mul_of_nonneg_right r₂ hc, mul_le_mul_of_nonneg_right det_eq_lem_278 hc, mul_le_mul_of_nonneg_right det_eq_lem_278 hh]

end Arithmetic2.Brody
