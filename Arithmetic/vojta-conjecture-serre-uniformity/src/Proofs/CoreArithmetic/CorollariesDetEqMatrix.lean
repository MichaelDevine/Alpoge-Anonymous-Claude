module
public import Proofs.MatrixLinear.CorollariesMatrixZmod8Part2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma det_eq_of_matrix_zmod_lem_8 (a b X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodMatrixDef_16 (a * X * b) (a * Y * b) = a.det * b.det * matrixZmodMatrixDef_16 X Y := by
  simp only [matrixZmodMatrixDef_16, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

private lemma matrix_det_zmod_eq_lem_4 (a b X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (a * X * b).det = a.det * b.det * X.det := by
  rw [det_mul, det_mul]; ring

private lemma matrix_det_zmod_eq_lem_16 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixZmodMatrixDef_16 X.adjugate Y.adjugate = matrixZmodMatrixDef_16 X Y := by
  simp only [matrixZmodMatrixDef_16, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

private lemma matrix_det_eq_of_zmod_lem (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : X.adjugate.det = X.det := by
  rw [det_adjugate]; simp

omit [Fact p.Prime] in
private lemma matrix_bij_zmod_lt_lem : Function.Involutive (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.adjugate) := by
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

private lemma matrix_bij_zmod_eq_lem (a b : GL (Fin 2) (ZMod p)) :
    Function.Bijective (fun Y : Matrix (Fin 2) (Fin 2) (ZMod p) => (a : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * (b : Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  refine ⟨fun Y Z h => ?_, fun Y => ⟨((a⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * ((b⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)), ?_⟩⟩
  · have := congrArg (fun W => ((a⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * W * ((b⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))) h
    simpa [mul_assoc] using this
  · simp [mul_assoc]

theorem CoreArithmeticNs320.convex_measure_eq_lem_12 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hF : CoreArithmeticNs320 F A c) (a b : GL (Fin 2) (ZMod p))
    (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) :
    CoreArithmeticNs320 (fun X => F ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) A (fun m X => c m ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := hF ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))
  refine ⟨h1, h2, fun m hm => h3 m ?_⟩
  rwa [matrix_det_zmod_eq_lem_4, hab, one_mul]

private lemma matrix_zmod_eq_of_det_lem_2 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a b : GL (Fin 2) (ZMod p))
    (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodDef_8 f ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p))) = matrixZmodDef_8 (fun Y => f ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) X := by
  unfold matrixZmodDef_8
  congr 1
  refine (Fintype.sum_bijective _ (matrix_bij_zmod_eq_lem a b) _ _ fun Y => ?_).symm
  rw [det_eq_of_matrix_zmod_lem_8, hab, one_mul]

private lemma core_arithmetic_eq_of_matrix_zmod_lem_30 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodDef_8 f X.adjugate = matrixZmodDef_8 (fun Y => f Y.adjugate) X := by
  unfold matrixZmodDef_8
  congr 1
  refine (Fintype.sum_bijective _ matrix_bij_zmod_lt_lem.bijective _ _ fun Y => ?_).symm
  rw [matrix_det_zmod_eq_lem_16]

theorem CoreArithmeticNs3774.convex_measure_eq_lem_12 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : CoreArithmeticNs3774 F)
    (a b : GL (Fin 2) (ZMod p)) (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) :
    CoreArithmeticNs3774 (fun X => F ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) := by
  obtain ⟨⟨⟨A, c, hc⟩, hS⟩, A', d, c', hd, hc', hq⟩ := hF
  refine ⟨⟨⟨A, _, hc.convex_measure_eq_lem_12 a b hab⟩, fun X τ => ?_⟩, A', d, _, hd, hc'.convex_measure_eq_lem_12 a b hab,
    fun m X => hq m _⟩
  exact (hS _ τ).trans (matrix_zmod_eq_of_det_lem_2 (fun Y => F Y τ) a b hab X)

theorem CoreArithmeticNs320.core_arithmetic_eq_of_matrix_zmod_lem_26 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hF : CoreArithmeticNs320 F A c) :
    CoreArithmeticNs320 (fun X => F X.adjugate) A (fun m X => c m X.adjugate) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := hF X.adjugate
  refine ⟨h1, h2, fun m hm => h3 m ?_⟩
  rwa [matrix_det_eq_of_zmod_lem]

theorem CoreArithmeticNs3774.core_arithmetic_eq_of_matrix_zmod_lem_26 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : CoreArithmeticNs3774 F) :
    CoreArithmeticNs3774 (fun X => F X.adjugate) := by
  obtain ⟨⟨⟨A, c, hc⟩, hS⟩, A', d, c', hd, hc', hq⟩ := hF
  refine ⟨⟨⟨A, _, hc.core_arithmetic_eq_of_matrix_zmod_lem_26⟩, fun X τ => ?_⟩, A', d, _, hd, hc'.core_arithmetic_eq_of_matrix_zmod_lem_26,
    fun m X => hq m _⟩
  exact (hS _ τ).trans (core_arithmetic_eq_of_matrix_zmod_lem_30 (fun Y => F Y τ) X)

end Corollaries
