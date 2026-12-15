module
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings126
public import Proofs.PolynomialRings.PolynomialRingsNs1596WittSubspaceMvpoly
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs858
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.PolynomialRingsNs264 Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596

namespace CoreArithmeticNs3310

variable {G L G' : ℕ → ℕ}

theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F} (ht : Exceptional e t) :
    Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

theorem abelian_heights_le_lem_18 (hG : Lift G G') (g : ℕ) : g ≤ G g := (hG.1.core_arithmetic_le_lem_36 g).le

theorem abelian_heights_le_lem_250 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g : ℕ) : L (G g) ≤ G' g :=
  hG.le (i := 2) ((hL _).trans le_rfl) (by norm_num)

theorem abelian_heights_le_lem_984 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g d : ℕ) : L (G g + d) ≤ G' (g + d) := by
  have h₁ : G g ≤ G^[1] (g + d) := hG.1.1 (Nat.le_add_right g d)
  have h₂ : d ≤ G^[1] (g + d) := (Nat.le_add_left d g).trans (hG.1.core_arithmetic_le_lem_262 1 _)
  exact hG.le (i := 3) ((hL _).trans (hG.1.abelian_heights_le_lem_2 (hG.1.log_le_lem_14 h₁ h₂))) (by norm_num)

theorem abelian_heights_le_lem_446 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.IsPrimeSpectrumIdealNormIdealLtPred4 y := by
  unfold Pair.IsPrimeSpectrumIdealNormIdealLtPred4
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem discr_log_abs_le_lem_36 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem coeff_abs_le_of_finrank_lem (k : ℕ) {g g' : ℕ} (h : g ≤ g') {x : ℝ} (hx : 0 ≤ x) :
    ((k : ℝ) + 1 / (g' + 1)) * x ≤ (k + 1 / (g + 1)) * x := by
  have : (1 : ℝ) / (g' + 1) ≤ 1 / (g + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  exact mul_le_mul_of_nonneg_right (by linarith) hx

theorem abelian_heights_prop_lem_724 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : IsPolynomialRingsEqPred1172 G) (hV : IsWittSubspaceEqPred666 L) :
    IsPolynomialRingsEqPred308 G' := by
  intro g P T m k N f p q hfb diff_on_diff_exists_lem_8 hp hq F _ _ y hy
  have hg := abelian_heights_le_lem_18 hG g
  rcases hV (G g) P T m k N f p q (polynomial_rings_prop_lem_1628 hg hfb) (hF g P T m k N f hfb.1 diff_on_diff_exists_lem_8)
    (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (abelian_heights_prop_lem_178 (abelian_heights_le_lem_250 hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := coeff_abs_le_of_finrank_lem k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast abelian_heights_le_lem_984 hG hL g _
    have hΛ := discr_log_abs_le_lem_36 F
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem abelian_heights_prop_lem_226 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : IsPolynomialRingsEqPred1172 G) (hV : IsMvpolyPolyLogHeightLePred6 L) :
    IsPolynomialRingsEqPred1520 G' := by
  intro g P T m k N f p q hfb diff_on_diff_exists_lem_8 hp hq F _ _ y hy
  have hg := abelian_heights_le_lem_18 hG g
  rcases hV (G g) P T m k N f p q (polynomial_rings_prop_lem_1628 hg hfb) (hF g P T m k N f hfb.1 diff_on_diff_exists_lem_8)
    (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (abelian_heights_prop_lem_178 (abelian_heights_le_lem_984 hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := coeff_abs_le_of_finrank_lem k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast abelian_heights_le_lem_984 hG hL g _
    simp only at hI ⊢
    linarith

theorem abelian_heights_prop_lem_342 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : IsPolynomialRingsEqPred1172 G) (hV : LangVojtaWith L) :
    IsPolynomialRingsEqPred1304 G' := by
  intro g P T m f hfb diff_on_diff_exists_lem_8 hind F _ _ y hy
  have hg := abelian_heights_le_lem_18 hG g
  rcases hV (G g) P T m f (polynomial_rings_prop_lem_1628 hg hfb) (hF g P T m 0 _ f hfb.1 diff_on_diff_exists_lem_8) hind F y hy with hE | hI
  · exact Or.inl (abelian_heights_prop_lem_178 (abelian_heights_le_lem_250 hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast abelian_heights_le_lem_250 hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast abelian_heights_le_lem_984 hG hL g _
    have hΛ := discr_log_abs_le_lem_36 F
    have ht := mul_le_mul_of_nonneg_right hA (abelian_heights_le_lem_446 P y)
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem abelian_heights_prop_lem_228 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : IsPolynomialRingsEqPred1172 G) (hV : IsWittSubspaceEqPred1030 L) :
    IsPolynomialRingsEqPred448 G' := by
  intro g P T m f hfb diff_on_diff_exists_lem_8 hind F _ _ y hy
  have hg := abelian_heights_le_lem_18 hG g
  rcases hV (G g) P T m f (polynomial_rings_prop_lem_1628 hg hfb) (hF g P T m 0 _ f hfb.1 diff_on_diff_exists_lem_8) hind F y hy with hE | hI
  · exact Or.inl (abelian_heights_prop_lem_178 (abelian_heights_le_lem_984 hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast abelian_heights_le_lem_250 hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast abelian_heights_le_lem_984 hG hL g _
    have hd : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := div_nonneg (discr_log_abs_le_lem_36 F) (Nat.cast_nonneg _)
    have ht := mul_le_mul_of_nonneg_right hA (abelian_heights_le_lem_446 P y)
    have hm := mul_le_mul_of_nonneg_right hA hd
    simp only at hI ⊢
    linarith

end CoreArithmeticNs3310

theorem abelian_heights_eq_lem_2068 : IsPolynomialRingsLePred92 := fun _ _ _ hG hL hF =>
  ⟨CoreArithmeticNs3310.abelian_heights_prop_lem_724 hG hL hF, CoreArithmeticNs3310.abelian_heights_prop_lem_226 hG hL hF, CoreArithmeticNs3310.abelian_heights_prop_lem_342 hG hL hF,
    CoreArithmeticNs3310.abelian_heights_prop_lem_228 hG hL hF⟩

end Arithmetic2.PolynomialRingsNs858
