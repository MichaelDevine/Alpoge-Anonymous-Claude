module

public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem matrix_zmod_eq_zero_lem_12 (S : WittSubspaceNs1120 D) {n r : ℕ} {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hf : ConvexMeasureNs1216 p a) {s s' : ℤ}
    (hu : IsUnit (((s - s' : ℤ)) : ZMod (p ^ n))) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    ∃ T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → T i j = 0) ∧
      (∀ i, IsUnit (T i i)) ∧
      zmodZmodDef_46 S n a Z s = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (a ∘ Fin.rev) fun ω => T.mulVec (sumDef_528 (s' : ZMod (p ^ n)) (Z ω)) := by
  have hu' : IsUnit ((s' : ZMod (p ^ n)) - (s : ZMod (p ^ n))) := by
    have e : (s' : ZMod (p ^ n)) - (s : ZMod (p ^ n)) = -(((s - s' : ℤ)) : ZMod (p ^ n)) := by
      push_cast; ring
    rw [e]
    exact hu.neg
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, h_step_hyp_18556, hT₂, h_step_hyp_39290⟩ :=
    ConvexMeasureNs188.matrix_det_eq_lem_22 r (s' : ZMod (p ^ n)) (s : ZMod (p ^ n)) hu'
  have hx : MatrixLinearNs1134 fun ω => C *ᵥ Z ω := MatrixLinearNs532.matrix_linear_eq_of_matrix_det_lem_130 IsConvexMeasureExistsPred82 hC
  have diff_det_eq_of_matrix_lem_6 : IsUnit T₂.det := MatrixLinearNs532.det_prop_of_matrix_lem_48 hT₂ h_step_hyp_39290
  haveI : Invertible T₂ := Matrix.invertibleOfIsUnitDet T₂ diff_det_eq_of_matrix_lem_6
  have h_step_hyp_8504 : (T₂⁻¹).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hT₂
  have hinv : T₂⁻¹ * T₂ = 1 := Matrix.nonsing_inv_mul T₂ diff_det_eq_of_matrix_lem_6
  have hdiag : ∀ j, IsUnit (T₂⁻¹ j j) := by
    intro j
    have e : (T₂⁻¹ * T₂) j j = 1 := by rw [hinv, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at e
    · exact isUnit_iff_exists_inv.2 ⟨_, e⟩
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [h_step_hyp_8504 h, zero_mul]
      · rw [hT₂ h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  refine ⟨(T₂⁻¹).submatrix Fin.rev Fin.rev, fun i j hij => h_step_hyp_8504 (Fin.rev_lt_rev.2 hij), fun i => hdiag _, ?_⟩
  have e1 : zmodZmodDef_46 S n a Z s = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a fun ω => C *ᵥ Z ω := by
    have e : (fun ω => sumDef_528 (s : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [sumDef_528, h1, Matrix.mulVec_mulVec]
    unfold zmodZmodDef_46
    rw [e]
    exact convex_measure_eq_of_matrix_zmod_lem_8 S ha hf hT₁ h_step_hyp_18556 hx
  rw [e1, MatrixLinearNs532.matrix_linear_eq_of_zmod_lem_80 S ha hx]
  congr 1
  funext ω i
  have hy : ∀ k, sumDef_528 (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) = (T₂ *ᵥ (C *ᵥ Z ω)) k := by
    intro k
    have e : sumDef_528 (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) =
        ((matrixDef_820 r (s' : ZMod (p ^ n))).submatrix Fin.rev id *ᵥ Z ω) k := rfl
    rw [e, h2, Matrix.mulVec_mulVec]
  calc ((C *ᵥ Z ω) ∘ Fin.rev) i = ((T₂⁻¹ * T₂) *ᵥ (C *ᵥ Z ω)) (Fin.rev i) := by
        rw [hinv, Matrix.one_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * (T₂ *ᵥ (C *ᵥ Z ω)) k := by
        rw [← Matrix.mulVec_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * sumDef_528 (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) := by
        simp only [hy]
    _ = ∑ j, T₂⁻¹ (Fin.rev i) (Fin.rev j) * sumDef_528 (s' : ZMod (p ^ n)) (Z ω) j := by
        rw [← Equiv.sum_comp Fin.revPerm]
        simp only [Fin.revPerm_apply, Fin.rev_rev]
    _ = ((T₂⁻¹).submatrix Fin.rev Fin.rev *ᵥ sumDef_528 (s' : ZMod (p ^ n)) (Z ω)) i := rfl

end ArtinDedekindLSeries.ArtinGaloisNs38
