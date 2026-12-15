module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.ConvexMeasureNs1192MatrixPrimeAbs
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2
public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)

theorem witt_subspace_eq_lem_1390 (m r : ℕ) : MatrixLinearNs1134 (fun ω (α : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) := by
  have h := matrix_linear_eq_of_zmod_lem_106 (p := p) (ι := ι) (1 : MatrixLinearNs806 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) ω) =
      fun ω (α : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω := by
    funext ω l
    rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  rwa [e] at h

theorem witt_subspace_prop_of_matrix_det_lem {n : ℕ} {w : Matrix (Fin n) (Fin n) (WittSubspaceNs46 p)} (h : IsUnit w.det) :
    IsFrame w := by
  have e : (w.map (WittVector.constantCoeff : WittSubspaceNs46 p →+* AlgClosureLoc6 p)).det = WittVector.constantCoeff w.det :=
    (RingHom.map_det _ _).symm
  have hu : IsUnit (w.map (WittVector.constantCoeff : WittSubspaceNs46 p →+* AlgClosureLoc6 p)) := by
    rw [Matrix.isUnit_iff_isUnit_det, e]
    exact h.map _
  exact Matrix.linearIndependent_rows_iff_isUnit.2 hu

theorem matrix_lt_lem_126 (t : WittSubspaceNs46 p) (j : ℕ) :
    IsMatrixPrimeLtPred r t j = matrixDef_820 r (1 : WittSubspaceNs46 p) *
      Matrix.diagonal (fun l : Fin (r + 1) => if (l : ℕ) < j then t ^ (l : ℕ) else 1) := by
  ext i l
  simp only [IsMatrixPrimeLtPred, Matrix.of_apply, Matrix.mul_diagonal]
  split_ifs <;> ring

theorem matrix_det_eq_lem_198 {t : WittSubspaceNs46 p} (ht : IsUnit t) (j : ℕ) : IsFrame (IsMatrixPrimeLtPred r t j) := by
  refine witt_subspace_prop_of_matrix_det_lem ?_
  rw [matrix_lt_lem_126, Matrix.det_mul, poly_matrix_det_eq_lem, one_mul, Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun l _ => ?_
  split_ifs
  · exact ht.pow _
  · exact isUnit_one

theorem witt_subspace_eq_lem_1086 {ξ : MatrixZmodStruct10 W (m + 1)} (hξ : IsWittSubspaceEqPred172 S U lam m ξ) {t : WittSubspaceNs46 p} (ht : IsUnit t)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) :
    ξ (fun l : Fin (r + 1) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p m)) (IsMatrixPrimeLtPred r t (r + 1)) a = ξ (fun l : Fin (r + 1) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p m)) (matrixDef_820 r t) a := by
  have hw : IsMatrixPrimeLtPred r t (r + 1) = Matrix.of fun (α l : Fin (r + 1)) => t ^ (α : ℕ) * matrixDef_820 r t α l := by
    ext i l
    simp only [IsMatrixPrimeLtPred, Matrix.of_apply, matrixDef_820, if_pos l.2, one_pow, mul_one]
    by_cases artin_galois_eq_lem_4524 : (i : ℕ) ≤ l
    · have e : t ^ (l : ℕ) = t ^ (i : ℕ) * t ^ ((l : ℕ) - i) := by rw [← pow_add, Nat.add_sub_cancel' artin_galois_eq_lem_4524]
      rw [e]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show (l : ℕ) < i by omega)]
  rw [hw]
  exact hξ.2.unit _ _ a (fun α => t ^ (α : ℕ)) (witt_subspace_eq_lem_1390 ι m r)
    (witt_subspace_prop_of_matrix_det_lem (by rw [poly_matrix_det_eq_lem]; exact isUnit_one)) fun α => ht.pow _

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192
