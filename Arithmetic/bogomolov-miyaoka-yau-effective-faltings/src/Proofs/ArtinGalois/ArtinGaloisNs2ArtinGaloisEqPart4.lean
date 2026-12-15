import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem artin_galois_eq_lem_1908 : IsArtinGaloisEqPred1206 := by
  intro k hC hH hD hN hV L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d z e hd hz h_eq_hyp_3604 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hb
  obtain ⟨⟨convexMeasureDef_642, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨s0, s1⟩, ⟨matrixLinearDef_936, g1⟩, -⟩ := hh n d hd
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := hN L Ω F t hb hg ρ r E η ξ hE K hK B hI
  have hn : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast (hC L Ω F t hb hg ρ r E η ξ hE).2.1
  have dot := hD L Ω F t hb hg ρ r E η ξ hE K hK B hI n d hd
  have d1 := dot _ _ _ z matrixLinearDef_936 g1 hz m1
  have d2 := dot _ _ _ 0 s0 s1 matrix_linear_eq_zero_lem_1228 log_sum_prod_exists_lem
  have d3 := dot _ _ _ 0 convexMeasureDef_642 l1 matrix_linear_eq_zero_lem_1228 abelian_heights_eq_lem_2914
  rw [mvpolyPolySumDef_62.val_fld_2324.mvpoly_poly_eq_lem_20] at d2 d3
  have core_arithmetic_eq_lem_8186 : ∀ (ι : Type) [Fintype ι] (s : ι → K), s ≠ 0 → IsMatrixLinearLePred8 L Ω B (IsSubmoduleIffPred s) := fun ι _ s hs => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
    rw [IsSubmoduleIffPred, dif_pos ⟨s i, by simp, hi⟩]
    exact hI.core_arithmetic_eq_lem_8186 _
  have h_step_hyp_10220 : ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → IsMatrixLinearLePred8 L Ω B (IsSubmoduleIffPred (algebraMap F K ∘ s)) := fun ι _ s hs =>
    core_arithmetic_eq_lem_8186 _ _ fun h => hs (funext fun i => by simpa using congrFun h i)
  have hf : IsMatrixLinearLePred8 L Ω B (convex_measure_eq_lem_120 K t) := core_arithmetic_eq_lem_8186 _ _ (Function.ne_iff.2 ⟨0, by simp⟩)
  have PolynomialRingsNs1028 : B (cont_deriv_norm_eq_lem_4 K d) (artinGaloisDef_34 t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d2 hn) (h_step_hyp_10220 _ _ s0 _ h_eq_hyp_3604)
  have lF : B (IsSubmoduleIffPred (algebraMap F K ∘ fun q : E.l => q.1)) (artinGaloisDef_34 t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d3 hn) (h_step_hyp_10220 _ _ convexMeasureDef_642 _ h_eq_hyp_3604)
  have IsArtinGaloisExistsPred252 : B (convex_measure_eq_lem_120 K t) (artinGaloisDef_34 t K E d) = 0 := by
    have f1 := (hI.polynomial_rings_mem_of_has_deriv_deriv_lem F _ rfl _ _ s0).fibre
    have f2 := (hI.polynomial_rings_mem_of_has_deriv_deriv_lem F _ rfl _ _ matrixLinearDef_936).fibre
    rw [s1, SchemesCurvesNs8.matrix_linear_le_lem_708, k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2456] at f1
    rw [g1, SchemesCurvesNs8.matrix_linear_le_lem_708, k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2456] at f2
    refine mul_left_cancel₀ hn.ne' ?_
    rw [artinGaloisDef_34, map_sub, map_add, mul_sub, mul_add, matrix_linear_eq_lem_12938, cont_deriv_norm_eq_lem_4, f1, f2]
    push_cast
    ring
  have MatrixLinearNs1342 : B (artinGaloisDef_1328 t K E) (artinGaloisDef_34 t K E d) = 0 := by
    rw [artinGaloisDef_1328, LinearMap.map_smul₂, LinearMap.map_sub₂, LinearMap.map_smul₂, lF, IsArtinGaloisExistsPred252]
    simp
  have hχ : (0 : ℝ) < 2 * genus Ω F - 2 := by
    have : (2 : ℝ) ≤ genus Ω F := by exact_mod_cast hg
    linarith
  obtain ⟨C, hC'⟩ := k.family L Ω F t hb E.X
  refine ⟨fun N hN' => ?_, c1, c2, (mul_pos_iff_of_pos_left hn).1 (matrix_linear_eq_lem_12938 ▸ hχ), ?_, IsArtinGaloisExistsPred252, ?_, MatrixLinearNs1342, ?_⟩
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂]
    exact add_nonneg (h_step_hyp_10220 _ _ s0 _ hN') (smul_nonneg (Nat.cast_nonneg e) (hf _ hN'))
  · exact nonneg_of_mul_nonneg_right
      ((k.positivity L Ω F t hb hg C).1.trans (hV L Ω F t hb hg ρ r E η ξ hE K hK B hI C hC')) hn
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂, PolynomialRingsNs1028, IsArtinGaloisExistsPred252]
    simp
  · have : B (artinGaloisDef_34 t K E d) (artinGaloisDef_34 t K E d) = -B (artinGaloisDef_34 t K E d) (IsSubmoduleIffPred (algebraMap F K ∘ fun i : d => i.1.g.2)) := by
      nth_rewrite 2 [artinGaloisDef_34]
      rw [map_sub, map_add, hI.symm _ (cont_deriv_norm_eq_lem_4 K d), hI.symm _ (artinGaloisDef_1328 t K E), PolynomialRingsNs1028, MatrixLinearNs1342]
      ring
    rw [this, neg_le_neg_iff, le_div_iff₀' hn]
    exact d1

end Arithmetic2.Parshin.ArtinGaloisNs2
