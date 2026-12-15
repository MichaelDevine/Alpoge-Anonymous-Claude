module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs740PolyCoeffEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphPolyNsPolyMvpolyPolyEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart18

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphPolyNs2

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 (v : Fin k) : F.matrix_linear_eq_lem_10600 v ≠ 0 := by
  unfold WittSubspaceNs1028.matrix_linear_eq_lem_10600 WittSubspaceNs1028.polyProdDef_6
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem poly_coeff_eq_zero_lem_8 (i : ℕ) (v : Fin k) : ∃ q : ℚ[X], ∀ j < i,
    (q * ((F.polyProdDef_6 v).map (Int.castRingHom ℚ)).comp
      (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i).coeff j = if j = 0 then 1 else 0 := by
  set p : ℚ[X] := ((F.polyProdDef_6 v).map (Int.castRingHom ℚ)).comp
    (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i with hp
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp, Polynomial.eval_pow, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
      Polynomial.eval_intCast_map]
    exact pow_ne_zero _ (by simpa [WittSubspaceNs1028.matrix_linear_eq_lem_10600] using polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 F v)
  have hcop : IsCoprime (Polynomial.X ^ i) p :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).2
      (by rwa [Polynomial.X_dvd_iff])).pow_left
  obtain ⟨a, c, h⟩ := hcop
  refine ⟨c, fun j hj => ?_⟩
  have e : c * p = 1 - a * Polynomial.X ^ i := by rw [← h]; ring
  rw [e, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 hj),
    sub_zero]

theorem matrix_linear_le_lem_1006 {b : ℕ} (B : ℕ → MatrixLinearNs1896 A.M) {i : ℕ} (hi : i ∈ matrixDef_852 F.MatrixLinearNs1918 b) (q : Fin k → ℚ[X])
    (e : ℕ) : ((B i).b e).map (CombinatoricsGraphPolyNs.polyMatrixCoeffDef_6 F q i e) ≤ F.wittSubspaceDef_330 b B := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [WittSubspaceNs1028.wittSubspaceDef_330, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
  intro v
  have hg : (F.E.g v).det ≠ 0 := by
    rw [F.E.cast v, F.prop_fld_1092 v]
    simp [convexMeasureDef_306, Matrix.det_fin_two]
  have core_arithmetic_eq_lem_15176 : ((B i).b e).map (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - i)) i (2 * F.MatrixLinearNs1918) *
      matrixCoeffDef_6 (q v) i i * matrixMatrixDef_86 (F.E.g v) i e) ≤ F.AbsAbsVariant b B v := by
    rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    refine le_trans (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (le_trans (CoreArithmeticNs170.Sub.matrix_le_lem_6 _
      (AnalyticZeroFree.convex_measure_le_of_matrix_det_lem_16 (B i) hg i e)) ((B i).matrix_le_lem_232 hg (q v) i))) ?_
    unfold WittSubspaceNs1028.AbsAbsVariant polyMatrixMatrixDef
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ matrixDef_852 F.MatrixLinearNs1918 b) =>
      ((B i).mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) i).map (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - i)) i (2 * F.MatrixLinearNs1918))) i hi le_rfl
  exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 core_arithmetic_eq_lem_15176 (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, by funext j; rfl⟩)

theorem matrix_linear_le_lem_594 {b : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * F.MatrixLinearNs1918) (B : ℕ → MatrixLinearNs1896 A.M) {i : ℕ}
    (hi : i ∈ matrixDef_852 F.MatrixLinearNs1918 b) (e : ℕ) :
    ((B i).b e).map (matrixMatrixDef_262 ℚ (lift F (2 * F.MatrixLinearNs1918 - i) e)) ≤ (F.wittSubspaceDef_330 b B).map (matrixMatrixDef_262 ℚ F.MatrixLinearNs16) := by
  have h_le_hyp_14212 : i ≤ 2 * F.MatrixLinearNs1918 := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_Icc] at ht
    calc t * b ≤ 2 * F.MatrixLinearNs1918 / b * b := Nat.mul_le_mul_right b ht.2
      _ = 2 * F.MatrixLinearNs1918 := Nat.div_mul_cancel h_step_hyp_29220
  choose q hq using fun v => poly_coeff_eq_zero_lem_8 F i v
  rw [CombinatoricsGraphPolyNs.combinatorics_graph_eq_of_poly_coeff_lem F h_le_hyp_14212 q hq e, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (matrix_linear_le_lem_1006 F B hi q e)

end ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphPolyNs2
