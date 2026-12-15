module
public import Proofs.PolynomialRings.PolynomialRingsNs1326MvpolyPolyEq
public import Proofs.ArtinGalois.LogCotangentPolynomialRingsLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

open PolynomialRingsNs1326 ArtinGaloisNs266 ArtinGaloisNs2970 in
theorem polynomial_rings_eq_lem_2564 : PolynomialRingsNs1326 := by
  intro G G' matrix_eq_zero_lem_168 hT h_eq_hyp_2758 h_mem_hyp_1024 val_fld_5022 S g θ hA L _ _ _ _ δ h_step_hyp_22822 b T H hδ hH o e he h0
  classical
  obtain ⟨Ω, _, _, _, _, Z, Φ, ζ, n, N, f, V, IsConvexMeasureExistsPred82, h_step_hyp_19058, h_step_hyp_21332, hn, h_ne_zero_hyp_784, hV, h_step_hyp_4658, hfh, hfe, h_coeff_eq_hyp_20, polynomial_rings_eq_lem_148, hinv⟩ :=
    polynomial_rings_prop_lem_1548 matrix_eq_zero_lem_168.1 hT h_eq_hyp_2758 h_mem_hyp_1024 val_fld_5022 S hA hδ hH he h0
  have h_le_hyp_11598 : G^[5] g + 15 ≤ G^[20] g := by
    have := matrix_eq_zero_lem_168.1.artin_galois_le_lem_3310 15 (G^[5] g)
    rwa [← Function.iterate_add_apply] at this
  have hbound : 3 * n + 30 ≤ G^[99] g := by
    have := artin_galois_le_lem_3614 matrix_eq_zero_lem_168.1 g
    omega
  have h5 : 5 ≤ G^[99] g := by omega
  refine ⟨n, f, V, hn.ne', h_ne_zero_hyp_784.trans (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 h5), hV.mono (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 hbound), h_step_hyp_4658, hfe,
    fun p x hx hxo h_step_hyp_5410 => ?_⟩
  have h_step_hyp_57490 : Z.Specialises S.E p := by
    have : p ∈ S.abelianHeightsDef_224 Z := by rw [h_step_hyp_21332]; trivial
    exact this
  obtain ⟨J, hJ1, -, val_fld_5744⟩ := mvpoly_poly_exists_lem_240 S IsConvexMeasureExistsPred82 h_step_hyp_19058 hx hxo h_step_hyp_57490
  obtain ⟨p', hp', h_step_hyp_29916⟩ := hJ1 Φ f h_coeff_eq_hyp_20 o he.1 h_step_hyp_5410
  refine ⟨p', hp', ?_, fun s hs y hy hyo h_step_hyp_58810 => ?_⟩
  · have h_step_hyp_49800 := polynomial_rings_mem_of_mvpoly_poly_lem_142 hJ1 IsConvexMeasureExistsPred82 hx he.1 hxo
    have := J.sub_mem h_step_hyp_29916 (J.nsmul_mem h_step_hyp_49800 n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact polynomial_rings_mem_lem_622 hH polynomial_rings_eq_lem_148 (val_fld_5744 _ _ this)
  · obtain ⟨σ, h_step_hyp_32206, h_step_hyp_14046⟩ := hinv s hs
    obtain ⟨w', h_step_hyp_50924, h_step_hyp_13208⟩ := mvpoly_poly_eq_lem_332 S IsConvexMeasureExistsPred82 h_step_hyp_19058 hx hxo h_step_hyp_57490 s
    have h_cont_hyp_218 := artin_galois_eq_of_mvpoly_poly_lem_320 S IsConvexMeasureExistsPred82 (σ : Ω →ₐ[S.E] Ω) (by rw [h_step_hyp_32206]; exact h_step_hyp_50924) hfh h_coeff_eq_hyp_20
    rw [h_step_hyp_14046] at h_cont_hyp_218
    obtain ⟨v, core_arithmetic_eq_lem_15176, hvy⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 hy h_step_hyp_13208
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => polynomial_rings_eq_of_mvpoly_poly_lem_434 hvy (hfh l)
    obtain ⟨q, hq, h_le_hyp_14648⟩ := hJ1 Φ _ h_cont_hyp_218 o he.1 (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact mul_ne_zero (pow_ne_zero _ core_arithmetic_eq_lem_15176) h_step_hyp_58810)
    have h0q := J.sub_mem h_le_hyp_14648 h_step_hyp_29916
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (polynomial_rings_eq_zero_lem_498 S (val_fld_5744 _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N core_arithmetic_eq_lem_15176))
    have h_eq_hyp_9734 : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [matrix_linear_eq_of_mvpoly_poly_lem_12, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N core_arithmetic_eq_lem_15176)]
    rw [← hqp, h_eq_hyp_9734]
    exact hq'

end Corollaries.LogCotangent
