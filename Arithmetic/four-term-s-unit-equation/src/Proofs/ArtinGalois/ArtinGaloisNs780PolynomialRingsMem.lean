import Proofs.SchemesCurves.ArtinGaloisNs780AbsSumNe

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial IntermediateField

namespace ArtinGaloisNs3150
variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

theorem polynomial_rings_mem_of_has_deriv_deriv_lem {D : Derivation K F F} {α : K} {x y : F} (h : FinPlaceStruct8 D α x y) : MatrixLinearNs232 K F := by
  refine ⟨⟨x, h.free, ?_⟩, fun g hg => ?_⟩
  · have hxm : x ∈ K⟮x⟯ := mem_adjoin_simple_self K x
    let a : K⟮x⟯ := ⟨algebraMap K F α * x + 1, add_mem (mul_mem (IntermediateField.algebraMap_mem _ α) hxm) (one_mem _)⟩
    let b : K⟮x⟯ := ⟨x ^ 3, pow_mem hxm 3⟩
    have hm : (X ^ 2 + (C a * X - C b) : K⟮x⟯[X]).Monic := by
      apply Monic.add_of_left (monic_X_pow 2)
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by decide)
      · exact lt_of_le_of_lt degree_C_le (by decide)
    have hy : IsIntegral K⟮x⟯ y := by
      refine ⟨_, hm, ?_⟩
      have e1 : (a : F) = algebraMap K F α * x + 1 := rfl
      have e2 : (b : F) = x ^ 3 := rfl
      simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]
      rw [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply, e1, e2]
      linear_combination h.eq
    have hfin : FiniteDimensional K⟮x⟯ K⟮x⟯⟮y⟯ := adjoin.finiteDimensional hy
    have htop : K⟮x⟯⟮y⟯ = ⊤ := by
      apply IntermediateField.restrictScalars_injective K
      rw [adjoin_simple_adjoin_simple, restrictScalars_top]
      exact h.gen
    have h2 : FiniteDimensional K⟮x⟯ (⊤ : IntermediateField K⟮x⟯ F) := htop ▸ hfin
    exact (topEquiv (F := K⟮x⟯) (E := F)).toLinearEquiv.finiteDimensional
  · exact RingHom.mem_range.mp (minpoly.mem_range_of_degree_eq_one K g
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hg.isIntegral)))

end ArtinGaloisNs3150

theorem artin_galois_eq_lem_5322 : IsSchemesCurvesEqPred62 := by
  intro hE hM hF hG h_det_hyp_42 hW p _ k L _ _ _ _ e f t y hp3 hsq IsPolyCoeffNatDegLePred6 hd
  obtain ⟨F, _, _, D, j, κ, E, ⟨α, x, y', hT, hD⟩, h1, h2, h3, h4⟩ := hM p k L e f t y hp3 hsq IsPolyCoeffNatDegLePred6 hd
  refine ⟨F, inferInstance, inferInstance, D, j, κ, E, ?_, h1, h2, h3, h4⟩
  intro hp2
  have hα : α ^ 3 ≠ 27 := by
    rcases hT with ⟨-, h2'⟩ | h_eq_hyp_8490
    · intro h; rw [h, sub_self, norm_zero] at h2'; exact zero_ne_one h2'
    · intro h
      have h_eq_hyp_3496 : ‖(27 : PadicAlgCl p)‖ ≤ 1 := by
        simpa using IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      have h_eq_hyp_9622 : 1 < ‖α‖ ^ 3 := one_lt_pow₀ h_eq_hyp_8490 (by norm_num)
      rw [← norm_pow, h] at h_eq_hyp_9622; linarith
  have hfl : IsDerivNormExistsPred D := hF p F D α x y' hD hα
  have hc : MatrixLinearNs232 (PadicAlgCl p) F := ArtinGaloisNs3150.polynomial_rings_mem_of_has_deriv_deriv_lem hD
  obtain ⟨l, hl⟩ := hE p
  refine ⟨hfl, hc, ?_⟩
  rcases hT with ⟨h_eq_hyp_8490, h2'⟩ | h_eq_hyp_8490
  · obtain ⟨A, hA⟩ := hG p F D l α x y' hl hD h_eq_hyp_8490 h2'
    exact hW p F D hp2 l A hA hfl hc
  · obtain ⟨A, hA⟩ := h_det_hyp_42 p F D l α x y' hl hD h_eq_hyp_8490
    exact hW p F D hp2 l A hA hfl hc

end Arithmetic2.ArtinGaloisNs780
