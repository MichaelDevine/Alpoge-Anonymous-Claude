module
public import Proofs.ArtinGalois.CoreArithmeticNs24MvpolyPolyStruct188

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field

namespace AbelianHeightsNs282

theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  have coreArithmeticDef_2274 : id ≤ G := fun n =>
    show n ≤ G n from (show n ≤ n + 2 by omega).trans ((Nat.le_self_pow (by omega) (n + 2)).trans (hG.2 n))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 k b)

theorem abelian_heights_le_lem_742 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (combinatorics_graph_le_lem_1586 hL.1 hi b).trans (hL.2 b)

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {τ : Type} {e e' : ℕ} {H : MvPolynomial τ ℤ} (h : Bounded2 e H) (he : e ≤ e') : Bounded2 e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right two_pos he)⟩

theorem abelian_heights_prop_lem_178 {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb he, hz⟩

theorem abelian_heights_prop_lem_492 {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : IsMvpolyPolyExistsPred246 e r t) (he : e ≤ e') : IsMvpolyPolyExistsPred246 e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

theorem abelian_heights_prop_lem_28 {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : Specialises (Sum.elim c' x') (Sum.elim c x)) : Specialises x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

theorem discr_log_abs_le_lem_16 (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (zero_le_logHeight₁ y) (Nat.cast_nonneg _)

end AbelianHeightsNs282

open AbelianHeightsNs282 in
theorem abelian_heights_eq_lem_2540 : IsArtinGaloisEqPred1480 := by
  intro hTU h_step_hyp_27950 h_step_hyp_33998 h_step_hyp_29500 h_step_hyp_47444 InfPlacePrimeCardStruct h_step_hyp_39358 core_arithmetic_eq_lem_21646 h_step_hyp_44922 G G' hL h_eq_hyp_746 h_step_hyp_5246 h_eq_hyp_2486 h_step_hyp_48220 hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT h_le_hyp_8720 hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', IdealIdealStruct, h_le_hyp_470, h_step_hyp_45532, hSp, h_lt_hyp_894⟩ := h_eq_hyp_2486 g σ ν F ρ S x v c hcard hρ hS hT h_le_hyp_8720
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (abelian_heights_prop_lem_178 (h_step_hyp_33998 G hG h_eq_hyp_746 g σ ν F S X c' x' c x h_step_hyp_45532 hSp hind)
      (abelian_heights_le_lem_742 hL (by norm_num) g))
  obtain ⟨v', hT', hv', matrix_eq_zero_lem_168⟩ := h_step_hyp_47444 G hG h_eq_hyp_746 h_step_hyp_5246 g σ ν ρ S X c' x' hcard hρ h_step_hyp_45532 h_lt_hyp_894
    (h_step_hyp_27950 σ ν X.K F ρ x' x (abelian_heights_prop_lem_28 hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, deriv_sum_eq_of_coeff_lem, x₀, e, hFG, h_step_hyp_10830, h_step_hyp_5298⟩ := h_step_hyp_39358 hTU h_step_hyp_44922 σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, h_step_hyp_39190, h_step_hyp_60806, hrel⟩ :=
    core_arithmetic_eq_lem_21646 G hG h_eq_hyp_746 hSR g σ ν S X c' x' v' IdealIdealStruct K₀ ι deriv_sum_eq_of_coeff_lem x₀ e hcard h_le_hyp_470 h_step_hyp_45532 hv' matrix_eq_zero_lem_168 hFG h_step_hyp_10830 h_step_hyp_5298
  rcases h_step_hyp_29500 G hG h_eq_hyp_746 h_step_hyp_48220 g σ ν S X c' x' 𝒢 h_step_hyp_45532 h_step_hyp_39190 F c x hSp with hE | ⟨z, h_step_hyp_56860, deriv_card_coeff_prop_lem, hzx⟩
  · exact .inr (.inl (abelian_heights_prop_lem_178 hE (abelian_heights_le_lem_742 hL (by norm_num) g)))
  have zmodDef_48 := InfPlacePrimeCardStruct hTU σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => h_step_hyp_56860 _ (h_step_hyp_60806 s l)
  have hle : (G^[60] g' : ℝ) ≤ G' g' := by exact_mod_cast abelian_heights_le_lem_742 hL (by norm_num) g'
  refine .inr (.inr (abelian_heights_prop_lem_492 (hrel F g' r hg' hr z x v c h_step_hyp_56860 hzx deriv_card_coeff_prop_lem zmodDef_48 hV ?_ ?_)
    (abelian_heights_le_lem_742 hL (by norm_num) g)))
  · exact (mul_le_mul_of_nonneg_right hle (discr_log_abs_le_lem_16 F)).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right hle (log_height_le_lem_88 _)).trans (hc j)

end Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
