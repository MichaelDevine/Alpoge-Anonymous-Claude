module
public import Proofs.Measure.MeasurePrimeFilter13
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureMatrixPrime6
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Submodule.SubmoduleLinearMapZmod19
public import Proofs.Measure.MeasureSubmoduleLinIndepLe5

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs3775
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ)

theorem aux_lem_13159 (m r : ℕ) : AuxNs2909 (fun ω (α : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω) := by
  have h := aux_lem_18355 (p := p) (ι := ι) (1 : aux_sym_2902 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) ω) =
      fun ω (α : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω := by
    funext ω l
    rw [AuxNs1518.aux_lem_32901]
  rwa [e] at h

theorem of_matrix_det_lem_2 {n : ℕ} {w : Matrix (Fin n) (Fin n) (AuxNs265 p)} (h : IsUnit w.det) :
    AuxNs564 w := by
  have e : (w.map (WittVector.constantCoeff : AuxNs265 p →+* aux_sym_7932 p)).det = WittVector.constantCoeff w.det :=
    (RingHom.map_det _ _).symm
  have hu : IsUnit (w.map (WittVector.constantCoeff : AuxNs265 p →+* aux_sym_7932 p)) := by
    rw [Matrix.isUnit_iff_isUnit_det, e]
    exact h.map _
  exact Matrix.linearIndependent_rows_iff_isUnit.2 hu

theorem matrix_lt_lem_5 (t : AuxNs265 p) (j : ℕ) :
    matrixPrimeDef_2 r t j = matrixDef_314 r (1 : AuxNs265 p) *
      Matrix.diagonal (fun l : Fin (r + 1) => if (l : ℕ) < j then t ^ (l : ℕ) else 1) := by
  ext i l
  simp only [matrixPrimeDef_2, Matrix.of_apply, Matrix.mul_diagonal]
  split_ifs <;> ring

theorem aux_lem_19441 {t : AuxNs265 p} (ht : IsUnit t) (j : ℕ) : AuxNs564 (matrixPrimeDef_2 r t j) := by
  refine of_matrix_det_lem_2 ?_
  rw [matrix_lt_lem_5, Matrix.det_mul, det_eq_lem_36, one_mul, Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun l _ => ?_
  split_ifs
  · exact ht.pow _
  · exact isUnit_one

theorem eq_of_nnreal_lem_163 {ξ : matrixZmodNnrealDef_2 W (m + 1)} (hξ : auxDef_1628 S U lam m ξ) {t : AuxNs265 p} (ht : IsUnit t)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) :
    ξ (fun l : Fin (r + 1) => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p m)) (matrixPrimeDef_2 r t (r + 1)) a = ξ (fun l : Fin (r + 1) => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p m)) (matrixDef_314 r t) a := by
  have hw : matrixPrimeDef_2 r t (r + 1) = Matrix.of fun (α l : Fin (r + 1)) => t ^ (α : ℕ) * matrixDef_314 r t α l := by
    ext i l
    simp only [matrixPrimeDef_2, Matrix.of_apply, matrixDef_314, if_pos l.2, one_pow, mul_one]
    by_cases aux_sym_5033 : (i : ℕ) ≤ l
    · have e : t ^ (l : ℕ) = t ^ (i : ℕ) * t ^ ((l : ℕ) - i) := by rw [← pow_add, Nat.add_sub_cancel' aux_sym_5033]
      rw [e]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show (l : ℕ) < i by omega)]
  rw [hw]
  exact hξ.2.unit _ _ a (fun α => t ^ (α : ℕ)) (aux_lem_13159 ι m r)
    (of_matrix_det_lem_2 (by rw [det_eq_lem_36]; exact isUnit_one)) fun α => ht.pow _

end aux_sym_10207.AuxNs829.AuxNs3775
