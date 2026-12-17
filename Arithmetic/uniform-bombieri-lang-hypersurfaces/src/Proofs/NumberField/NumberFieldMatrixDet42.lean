module
public import Proofs.NumberField.NumberFieldMatrixDet47

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

private def listProdDef_3 {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) : M :=
  (List.ofFn fun i : Fin n => f (n - 1 - i)).prod

private lemma aux_sym_9526 {M : Type*} [Monoid M] (f : ℕ → M) : listProdDef_3 f 0 = 1 := by
  simp [listProdDef_3]

private lemma aux_eq_lem_2682 {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) :
    listProdDef_3 f (n + 1) = f n * listProdDef_3 f n := by
  unfold listProdDef_3
  rw [List.ofFn_succ, List.prod_cons]
  refine congrArg₂ (· * ·) (by simp) (congrArg List.prod (congrArg _ (funext fun i => congrArg f ?_)))
  simp only [Fin.val_succ]
  omega

private lemma eq_of_matrix_zmod_lem_35 (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) :
    listProdDef_3 T (i + 1) = listProdDef_3 (fun j => T (j + 1)) i * T 0 := by
  induction i with
  | zero => simp [aux_eq_lem_2682, aux_sym_9526]
  | succ i ih => rw [aux_eq_lem_2682, ih, aux_eq_lem_2682, Matrix.mul_assoc]

private lemma zmod_lt_of_matrix_lem (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i < m → ∃ K : ZMod p, K • (Y i * listProdDef_3 T i) = listProdDef_3 (fun j => T (j + 1)) i * Y 0 := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [aux_sym_9526]⟩
  | succ i ih =>
    intro hi
    obtain ⟨K, hK⟩ := ih (by omega)
    refine ⟨K * k i, ?_⟩
    rw [aux_eq_lem_2682 (fun j => T (j + 1)), Matrix.mul_assoc, ← hK, Matrix.mul_smul,
      ← Matrix.mul_assoc, hrel i hi, aux_eq_lem_2682, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma matrix_zmod_le_lem (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i ≤ m → ∃ c : ZMod p, c • listProdDef_3 Y i = listProdDef_3 T i * ((T 0).adjugate * Y 0) ^ i := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [aux_sym_9526]⟩
  | succ i ih =>
    intro hi
    obtain ⟨c, hc⟩ := ih (by omega)
    obtain ⟨K, hK⟩ := zmod_lt_of_matrix_lem m T Y k hrel i (by omega)
    refine ⟨(T 0).det * K * c, ?_⟩
    have aux_sym_4786 : T 0 * ((T 0).adjugate * Y 0) = (T 0).det • Y 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    calc ((T 0).det * K * c) • listProdDef_3 Y (i + 1)
        = (T 0).det • (K • (Y i * listProdDef_3 T i)) * ((T 0).adjugate * Y 0) ^ i := by
          rw [aux_eq_lem_2682, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, ← hc, Matrix.mul_smul,
            smul_smul, smul_smul]
      _ = listProdDef_3 T (i + 1) * ((T 0).adjugate * Y 0) ^ (i + 1) := by
          rw [hK, eq_of_matrix_zmod_lem_35, pow_succ', Matrix.mul_assoc (listProdDef_3 _ i) (T 0),
            ← Matrix.mul_assoc (T 0), aux_sym_4786]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private lemma eq_of_matrix_det_lem_28 {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X * Z = s • 1) : Z * X = s • 1 := by
  have hu : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have aux_sym_5944 : Z = X⁻¹ * (s • 1) := by rw [← h, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  rw [aux_sym_5944, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu]

private lemma ne_zero_of_matrix_det_lem {X : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X = s • 1) : s ≠ 0 := by
  rintro rfl
  simp [h] at hX

private lemma of_matrix_det_lem_24 {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p} (N : ℕ)
    (h_step_37235 : X.det ≠ 0) (hXZ : X * Z = s • 1) (hc : Commute X Z) (hX : matrixZmodDef_25 (X ^ N)) :
    matrixZmodDef_25 (Z ^ N) := by
  obtain ⟨b, hb⟩ := hX
  have aux_sym_989 : b ≠ 0 := ne_zero_of_matrix_det_lem (by rw [Matrix.det_pow]; exact pow_ne_zero _ h_step_37235) hb
  have aux_sym_8200 : b • Z ^ N = s ^ N • 1 :=
    calc b • Z ^ N = X ^ N * Z ^ N := by rw [hb, Matrix.smul_mul, Matrix.one_mul]
      _ = (X * Z) ^ N := (hc.mul_pow N).symm
      _ = s ^ N • 1 := by rw [hXZ, smul_pow, one_pow]
  exact ⟨b⁻¹ * s ^ N, by rw [← smul_smul, ← aux_sym_8200, smul_smul, inv_mul_cancel₀ aux_sym_989, one_smul]⟩

private lemma det_ne_zero_of_matrix_zmod_lem_2 (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (hT : ∀ i, (T i).det ≠ 0)
    (n : ℕ) : (listProdDef_3 T n).det ≠ 0 := by
  induction n with
  | zero => simp [aux_sym_9526]
  | succ n ih => rw [aux_eq_lem_2682, Matrix.det_mul]; exact mul_ne_zero (hT n) ih

theorem matrix_of_det_zmod_lem (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hT : ∀ i, (T i).det ≠ 0) (hY : ∀ i, (Y i).det ≠ 0)
    (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i))
    (aux_sym_8200 : matrixZmodDef_25 (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod)
    (hP : matrixZmodDef_25 ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6)) :
    matrixZmodDef_25 (((Y 0).adjugate * T 0) ^ (6 * m)) := by
  change matrixZmodDef_25 (listProdDef_3 Y m) at aux_sym_8200
  change matrixZmodDef_25 (listProdDef_3 T m ^ 6) at hP
  set B := (T 0).adjugate * Y 0 with h_step_18648
  obtain ⟨a, ha⟩ := aux_sym_8200
  obtain ⟨c, hc⟩ := matrix_zmod_le_lem m T Y k hrel m le_rfl
  have h_step_55255 : listProdDef_3 T m * B ^ m = (c * a) • 1 := by rw [← hc, ha, smul_smul]
  have h_step_28935 := det_ne_zero_of_matrix_zmod_lem_2 T hT m
  have aux_sym_6184 : matrixZmodDef_25 ((B ^ m) ^ 6) :=
    of_matrix_det_lem_24 6 h_step_28935 h_step_55255
      (h_step_55255.trans (eq_of_matrix_det_lem_28 h_step_28935 h_step_55255).symm) hP
  have h_step_14542 : B.det ≠ 0 := by
    rw [h_step_18648, Matrix.det_mul, Matrix.det_adjugate]
    exact mul_ne_zero (pow_ne_zero _ (hT 0)) (hY 0)
  have hBC : B * ((Y 0).adjugate * T 0) = ((Y 0).det * (T 0).det) • 1 := by
    rw [h_step_18648, Matrix.mul_assoc, ← Matrix.mul_assoc (Y 0), Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.adjugate_mul, smul_smul]
  exact of_matrix_det_lem_24 (6 * m) h_step_14542 hBC
    (hBC.trans (eq_of_matrix_det_lem_28 h_step_14542 hBC).symm) (by rw [pow_mul']; exact aux_sym_6184)

end AuxNs3019.AuxNs273
