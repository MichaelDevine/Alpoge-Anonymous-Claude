module
public import Proofs.CoreArithmetic.ConvexMeasureNs62DetMatrix4

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

private def matrixLinearDef_404 {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) : M :=
  (List.ofFn fun i : Fin n => f (n - 1 - i)).prod

private lemma matrix_linear_eq_lem_12082 {M : Type*} [Monoid M] (f : ℕ → M) : matrixLinearDef_404 f 0 = 1 := by
  simp [matrixLinearDef_404]

private lemma matrix_linear_eq_lem_2162 {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) :
    matrixLinearDef_404 f (n + 1) = f n * matrixLinearDef_404 f n := by
  unfold matrixLinearDef_404
  rw [List.ofFn_succ, List.prod_cons]
  refine congrArg₂ (· * ·) (by simp) (congrArg List.prod (congrArg _ (funext fun i => congrArg f ?_)))
  simp only [Fin.val_succ]
  omega

private lemma matrix_linear_eq_of_matrix_zmod_lem_18 (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) :
    matrixLinearDef_404 T (i + 1) = matrixLinearDef_404 (fun j => T (j + 1)) i * T 0 := by
  induction i with
  | zero => simp [matrix_linear_eq_lem_2162, matrix_linear_eq_lem_12082]
  | succ i ih => rw [matrix_linear_eq_lem_2162, ih, matrix_linear_eq_lem_2162, Matrix.mul_assoc]

private lemma zmod_eq_of_matrix_lem_12 (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i < m → ∃ K : ZMod p, K • (Y i * matrixLinearDef_404 T i) = matrixLinearDef_404 (fun j => T (j + 1)) i * Y 0 := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [matrix_linear_eq_lem_12082]⟩
  | succ i ih =>
    intro hi
    obtain ⟨K, hK⟩ := ih (by omega)
    refine ⟨K * k i, ?_⟩
    rw [matrix_linear_eq_lem_2162 (fun j => T (j + 1)), Matrix.mul_assoc, ← hK, Matrix.mul_smul,
      ← Matrix.mul_assoc, hrel i hi, matrix_linear_eq_lem_2162, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma zmod_eq_of_matrix_lem_6 (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i ≤ m → ∃ c : ZMod p, c • matrixLinearDef_404 Y i = matrixLinearDef_404 T i * ((T 0).adjugate * Y 0) ^ i := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [matrix_linear_eq_lem_12082]⟩
  | succ i ih =>
    intro hi
    obtain ⟨c, hc⟩ := ih (by omega)
    obtain ⟨K, hK⟩ := zmod_eq_of_matrix_lem_12 m T Y k hrel i (by omega)
    refine ⟨(T 0).det * K * c, ?_⟩
    have val_fld_2864 : T 0 * ((T 0).adjugate * Y 0) = (T 0).det • Y 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    calc ((T 0).det * K * c) • matrixLinearDef_404 Y (i + 1)
        = (T 0).det • (K • (Y i * matrixLinearDef_404 T i)) * ((T 0).adjugate * Y 0) ^ i := by
          rw [matrix_linear_eq_lem_2162, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, ← hc, Matrix.mul_smul,
            smul_smul, smul_smul]
      _ = matrixLinearDef_404 T (i + 1) * ((T 0).adjugate * Y 0) ^ (i + 1) := by
          rw [hK, matrix_linear_eq_of_matrix_zmod_lem_18, pow_succ', Matrix.mul_assoc (matrixLinearDef_404 _ i) (T 0),
            ← Matrix.mul_assoc (T 0), val_fld_2864]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private lemma matrix_linear_eq_of_matrix_det_lem_42 {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X * Z = s • 1) : Z * X = s • 1 := by
  have hu : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have IsConvexMeasureExistsPred82 : Z = X⁻¹ * (s • 1) := by rw [← h, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  rw [IsConvexMeasureExistsPred82, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu]

private lemma matrix_linear_ne_zero_of_matrix_det_lem {X : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X = s • 1) : s ≠ 0 := by
  rintro rfl
  simp [h] at hX

private lemma matrix_linear_prop_of_matrix_det_lem_36 {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p} (N : ℕ)
    (h_mem_hyp_2866 : X.det ≠ 0) (hXZ : X * Z = s • 1) (hc : Commute X Z) (hX : IsZmodMatrixZmodExistsPred (X ^ N)) :
    IsZmodMatrixZmodExistsPred (Z ^ N) := by
  obtain ⟨b, hb⟩ := hX
  have polynomial_rings_eq_lem_496 : b ≠ 0 := matrix_linear_ne_zero_of_matrix_det_lem (by rw [Matrix.det_pow]; exact pow_ne_zero _ h_mem_hyp_2866) hb
  have mvpoly_poly_tot_deg_le_lem_206 : b • Z ^ N = s ^ N • 1 :=
    calc b • Z ^ N = X ^ N * Z ^ N := by rw [hb, Matrix.smul_mul, Matrix.one_mul]
      _ = (X * Z) ^ N := (hc.mul_pow N).symm
      _ = s ^ N • 1 := by rw [hXZ, smul_pow, one_pow]
  exact ⟨b⁻¹ * s ^ N, by rw [← smul_smul, ← mvpoly_poly_tot_deg_le_lem_206, smul_smul, inv_mul_cancel₀ polynomial_rings_eq_lem_496, one_smul]⟩

private lemma det_ne_zero_of_matrix_lem_40 (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (hT : ∀ i, (T i).det ≠ 0)
    (n : ℕ) : (matrixLinearDef_404 T n).det ≠ 0 := by
  induction n with
  | zero => simp [matrix_linear_eq_lem_12082]
  | succ n ih => rw [matrix_linear_eq_lem_2162, Matrix.det_mul]; exact mul_ne_zero (hT n) ih

theorem matrix_linear_prop_of_matrix_det_lem_24 (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hT : ∀ i, (T i).det ≠ 0) (hY : ∀ i, (Y i).det ≠ 0)
    (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i))
    (mvpoly_poly_tot_deg_le_lem_206 : IsZmodMatrixZmodExistsPred (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod)
    (hP : IsZmodMatrixZmodExistsPred ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6)) :
    IsZmodMatrixZmodExistsPred (((Y 0).adjugate * T 0) ^ (6 * m)) := by
  change IsZmodMatrixZmodExistsPred (matrixLinearDef_404 Y m) at mvpoly_poly_tot_deg_le_lem_206
  change IsZmodMatrixZmodExistsPred (matrixLinearDef_404 T m ^ 6) at hP
  set B := (T 0).adjugate * Y 0 with h_step_hyp_21066
  obtain ⟨a, ha⟩ := mvpoly_poly_tot_deg_le_lem_206
  obtain ⟨c, hc⟩ := zmod_eq_of_matrix_lem_6 m T Y k hrel m le_rfl
  have h_le_hyp_15198 : matrixLinearDef_404 T m * B ^ m = (c * a) • 1 := by rw [← hc, ha, smul_smul]
  have h_eq_hyp_4996 := det_ne_zero_of_matrix_lem_40 T hT m
  have val_fld_3706 : IsZmodMatrixZmodExistsPred ((B ^ m) ^ 6) :=
    matrix_linear_prop_of_matrix_det_lem_36 6 h_eq_hyp_4996 h_le_hyp_15198
      (h_le_hyp_15198.trans (matrix_linear_eq_of_matrix_det_lem_42 h_eq_hyp_4996 h_le_hyp_15198).symm) hP
  have h_step_hyp_16512 : B.det ≠ 0 := by
    rw [h_step_hyp_21066, Matrix.det_mul, Matrix.det_adjugate]
    exact mul_ne_zero (pow_ne_zero _ (hT 0)) (hY 0)
  have hBC : B * ((Y 0).adjugate * T 0) = ((Y 0).det * (T 0).det) • 1 := by
    rw [h_step_hyp_21066, Matrix.mul_assoc, ← Matrix.mul_assoc (Y 0), Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.adjugate_mul, smul_smul]
  exact matrix_linear_prop_of_matrix_det_lem_36 (6 * m) h_step_hyp_16512 hBC
    (hBC.trans (matrix_linear_eq_of_matrix_det_lem_42 h_step_hyp_16512 hBC).symm) (by rw [pow_mul']; exact val_fld_3706)

end Corollaries.ConvexMeasureNs62
