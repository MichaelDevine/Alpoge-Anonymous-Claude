import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace CoreArithmeticNs1490

theorem core_arithmetic_eq_lem_7242 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    abelianHeightsDef_30 (fun i => f (u i)) = f (abelianHeightsDef_30 u) := by
  simp only [abelianHeightsDef_30, sum_eq_lem_856, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem core_arithmetic_eq_lem_25036 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (P : R × R) :
    matrix_linear_eq_of_matrix_lem_4 (f P.1, f P.2) = fun i => f (matrix_linear_eq_of_matrix_lem_4 P i) := by
  funext i
  fin_cases i <;> simp [matrix_linear_eq_of_matrix_lem_4, map_ofNat]

end CoreArithmeticNs1490

theorem CoreArithmeticNs1490 : AbelianHeightsNs386 := by
  intro h_step_hyp_7376 h_step_hyp_41150 F _ _
  obtain ⟨d, core_arithmetic_exists_lem_828, hd⟩ := h_step_hyp_41150
  let f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  set R : Set (AlgebraicClosure F) := {x | (d.map (algebraMap ℚ (AlgebraicClosure F))).IsRoot x}
    with hR
  have h_poly_hyp_88 : R.Finite := Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero core_arithmetic_exists_lem_828)
  set T : Set (AlgebraicClosure F) :=
    ⋃ x ∈ R, {y | (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + x + 2)).IsRoot y} with hT
  have h_supp_finite_hyp_2 : T.Finite := h_poly_hyp_88.biUnion fun x _ =>
    Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero two_pos _)
  apply Set.Finite.of_finite_image (f := fun u : Fin 4 → F => fun i => f (u i))
  · apply ((h_poly_hyp_88.prod h_supp_finite_hyp_2).image matrix_linear_eq_of_matrix_lem_4).subset
    rintro _ ⟨u, ⟨h3, hsum, h_val_hyp_110, hnot⟩, rfl⟩
    have hs : ∑ i, f (u i) = 0 := by rw [← map_sum, hsum, map_zero]
    have ho : abelianHeightsDef_30 (fun i => f (u i)) = 0 := by
      rw [CoreArithmeticNs1490.core_arithmetic_eq_lem_7242, h_val_hyp_110, map_zero]
    obtain ⟨c, hc | ⟨P, hP, h_step_hyp_54798⟩⟩ := (h_step_hyp_7376 (AlgebraicClosure F) _).1 ⟨hs, ho⟩
    · exfalso
      have h := congrFun hc 3
      simp [h3] at h
    · have hc1 : c = 1 := by
        have h := congrFun h_step_hyp_54798 3
        simp [h3, matrix_linear_eq_of_matrix_lem_4, map_ofNat] at h
        exact h
      subst hc1
      rw [one_smul] at h_step_hyp_54798
      have hPc : P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 := hP
      have witt_subspace_prop_of_mvpoly_poly_lem_138 : P.1 ∈ R := by
        by_contra hnr
        have coeff_ne_zero_of_val_lem : Polynomial.aeval P.1 d ≠ 0 := by
          rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        obtain ⟨hx, hy⟩ := hd (AlgebraicClosure F) f.fieldRange P hP coeff_ne_zero_of_val_lem
          (fun i => by rw [← congrFun h_step_hyp_54798 i]; exact RingHom.mem_fieldRange_self f (u i))
        obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 hx
        obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 hy
        apply hnot
        refine ⟨(x, y), ?_, ?_⟩
        · apply f.injective
          show f (y ^ 2) = f (x ^ 3 + x + 2)
          simp only [map_pow, map_add, map_ofNat, hx, hy]
          exact hPc
        · funext i
          apply f.injective
          have h := congrFun (CoreArithmeticNs1490.core_arithmetic_eq_lem_25036 f (x, y)) i
          simp only at h
          rw [← h, hx, hy]
          exact (congrFun h_step_hyp_54798 i).symm
      refine ⟨P, ⟨witt_subspace_prop_of_mvpoly_poly_lem_138, ?_⟩, h_step_hyp_54798.symm⟩
      rw [hT, Set.mem_iUnion₂]
      exact ⟨P.1, witt_subspace_prop_of_mvpoly_poly_lem_138, by simp [Polynomial.IsRoot, hPc]⟩
  · intro u _ v _ h
    funext i
    exact f.injective (congrFun h i)

end Arithmetic2.PlaneOctic
