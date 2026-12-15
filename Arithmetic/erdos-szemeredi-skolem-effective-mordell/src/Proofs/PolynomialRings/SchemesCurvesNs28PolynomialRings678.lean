module
public import Proofs.WittSubspace.AbelianHeightsCoreArithmeticNs3336
public import Proofs.MatrixLinear.SchemesCurvesNs28MatrixLinear604

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24.SchemesCurvesNs28

open MvPolynomial

noncomputable abbrev polynomialRingsDef_678 : Cone where
  θ := Unit
  η := Empty
  Φ := Unit
  A := Unit
  wt := Empty.elim
  I := ⊥
  IsMatrixLinearIffPred80 _ hG _ := by rw [Ideal.mem_bot.1 hG, map_zero]; exact zero_mem _
  integral y := y.elim
  k₁ := 0
  W _ := 1
  weighted_homog_eq_fld _ := isWeightedHomogeneous_one _ _
  bound _ := ∅
  eqn _ _ := 0
  abs_mem_lem_180 _ _ := zero_mem _
  Δ _ := 1
  weighted_homog_exists_fld _ := ⟨0, isWeightedHomogeneous_one _ _⟩
  matrix_det_dvd_fld _ := by simp
  span _ _ hG := by rw [Ideal.mem_bot.1 hG, mul_zero]; exact zero_mem _

variable (k : Type) [Field k] [CharP k 2]

noncomputable def polynomialRingsDef_824 : polynomialRingsDef_678.CoreArithmeticNs3336 (matrixLinearDef_8 k) where
  toBase := (renameEquiv ℤ (Equiv.sumEmpty Unit Empty)).toRingEquiv.toRingHom
  mvpoly_poly_fld := (renameEquiv k (Equiv.sumEmpty Unit Empty)).toAlgHom
  surj_eq_lem_6 := (renameEquiv ℤ _).surjective
  surj_fld_4 := (renameEquiv k _).surjective
  prop_fld_2384 := (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv ℤ _).injective
  prop_fld_774 := by
    rw [Ideal.map_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv k _).injective
  prop_fld_1686 G := map_rename _ _ G
  sum_exists_lem_64 d c hc := by
    refine ⟨rename Sum.inl c, ?_, ?_⟩
    · have h : polynomialRingsDef_678.mvpolyPolyIdealDef = 1 := by
        funext l
        rcases l with _ | l
        exacts [rfl, l.elim]
      rw [h]
      exact IsHomogeneous.rename_isHomogeneous hc
    · exact (rename_rename _ _ c).trans (rename_id_apply c)
  index := Function.Embedding.refl _
  convexMeasureDef_638 _ _ := ()
  frame_eq _ _ := by simp
  deriv_eq_lem_320 _ := (map_one _).symm
  prop_fld_908 φ h := (h ⟨φ, rfl⟩).elim
  covers _ _ x _ _ := matrix_linear_prop_of_mvpoly_poly_lem_140 k x
  regular x _ _ := ⟨matrix_linear_prop_of_mvpoly_poly_lem_314 k _, (), by simp⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs24.SchemesCurvesNs28
