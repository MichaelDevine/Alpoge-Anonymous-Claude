module
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
public import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLtPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs830
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs532

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}

def matrixZmodMatrixDef_12 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i l => (p : ZMod (p ^ n)) ^ ((l : ℕ) - i) * M i l

omit [Fact p.Prime] in
theorem matrix_zmod_prop_lem_4 (i : Fin r) (y : ZMod (p ^ n)) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))).BlockTriangular
      id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [Fact p.Prime] in
theorem zmod_eq_of_matrix_lem_14 {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hM : M.BlockTriangular id)
    (i : Fin r) (y : ZMod (p ^ n)) :
    matrixZmodMatrixDef_12 (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) * matrixZmodMatrixDef_12 M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [matrixZmodMatrixDef_12, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [matrixZmodMatrixDef_12, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [Fact p.Prime] in
theorem matrix_prime_zmod_eq_lem : matrixZmodMatrixDef_12 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [matrixZmodMatrixDef_12]
  · simp [matrixZmodMatrixDef_12, Matrix.one_apply_ne h]

omit [Fact p.Prime] in
theorem matrix_zmod_eq_lem_16 (s : ZMod (p ^ n)) : matrixZmodMatrixDef_12 (matrixDef_820 r s) = matrixDef_820 r ((p : ZMod (p ^ n)) * s) := by
  ext i l
  simp only [matrixZmodMatrixDef_12, matrixDef_820, Matrix.of_apply]
  ring

theorem zmod_eq_lem_744 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hia : IsConvexMeasureLePred148 p a) (i : Fin r) (y : ZMod (p ^ n))
    {G : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hG : MatrixLinearNs1134 G) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) *ᵥ G ω) =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a G := by
  have coeff_ne_zero_of_val_lem : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
  have h := AnalyticZeroFree.Cone.zmod_eq_lem_790 S ha coeff_ne_zero_of_val_lem 1 (fun m μ hμ => by simpa using hia.2 i m μ hμ) 1 y hG
  simp only [Units.val_one, one_mul, Fin.val_one, pow_one] at h
  simpa only [matrix_linear_eq_lem_5586 coeff_ne_zero_of_val_lem] using h

theorem convex_measure_eq_zero_lem_1130 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hia : IsConvexMeasureLePred148 p a)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (i : Fin r) (y : ZMod (p ^ n))
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧ ∀ G : towerBound → Fin (r + 1) → ZMod (p ^ n), MatrixLinearNs1134 G →
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => matrixZmodMatrixDef_12 M *ᵥ G ω) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a G) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ∀ G : towerBound → Fin (r + 1) → ZMod (p ^ n), MatrixLinearNs1134 G →
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => matrixZmodMatrixDef_12 (transvection i.castSucc i.succ y * M) *ᵥ G ω) =
          AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a G := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(matrix_zmod_prop_lem_4 i y).mul hu, fun j => ?_, fun G hG => ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have hY : MatrixLinearNs1134 fun ω => matrixZmodMatrixDef_12 M *ᵥ G ω := by
      refine matrix_linear_eq_of_matrix_det_lem_130 hG (det_prop_of_matrix_lem_48 (fun j l h => ?_) fun j => ?_)
      · simp only [matrixZmodMatrixDef_12, Matrix.of_apply, hu h, mul_zero]
      · simp [matrixZmodMatrixDef_12, hd j]
    rw [zmod_eq_of_matrix_lem_14 hu]
    simp only [← Matrix.mulVec_mulVec]
    rw [zmod_eq_lem_744 S ha hia i y hY, hm G hG]

omit [Fact p.Prime] in
theorem det_prop_of_matrix_lem_28 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (hM : IsUnit M.det) :
    IsUnit (M.submatrix Fin.rev id).det := by
  rw [show M.submatrix Fin.rev id = M.submatrix (Fin.revPerm : Equiv.Perm (Fin (r + 1))) id from rfl,
    Matrix.det_permute]
  refine IsUnit.mul ?_ hM
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (r + 1)))) with hs | hs
  · rw [hs]
    simp
  · rw [hs]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact isUnit_one.neg

theorem prime_zmod_eq_lem_8 {u v : ℤ} (h : ((u : ℤ) : ZMod p) ≠ (v : ZMod p)) :
    IsUnit ((u : ZMod (p ^ n)) - (v : ZMod (p ^ n))) := by
  have hp : p.Prime := Fact.out
  have hd : ¬ (p : ℤ) ∣ u - v := fun hd => h ((ZMod.intCast_eq_intCast_iff_dvd_sub v u p).2 hd).symm
  have hc : Nat.Coprime (u - v).natAbs (p ^ n) :=
    Nat.Coprime.pow_right n ((hp.coprime_iff_not_dvd.2 fun h' => hd (Int.natCast_dvd.2 h')).symm)
  have hu : IsUnit (((u - v).natAbs : ℕ) : ZMod (p ^ n)) := (ZMod.isUnit_iff_coprime _ _).2 hc
  have he : (u : ZMod (p ^ n)) - v = ((u - v : ℤ) : ZMod (p ^ n)) := by push_cast; ring
  rw [he]
  rcases Int.natAbs_eq (u - v) with h1 | h1
  · rw [h1, Int.cast_natCast]
    exact hu
  · rw [h1, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

theorem matrix_linear_le_of_zmod_lem_4 {A : AbsAbsStruct r} (hA : IsConvexMeasureEqPred56 n A) {F : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F)
    {u : W.M.F} (hu : ConvexMeasureNs956 u) : 0 ≤ tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A F) u := by
  rw [convex_measure_eq_lem_500]
  unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (abs_sum_le_lem_160 u _ _)
  rw [convex_measure_eq_lem_500]
  exact AnalyticZeroFree.Cone.core_arithmetic_lt_lem_72 S (hA α) (convex_measure_eq_lem_5760 hF α) hu

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs830
