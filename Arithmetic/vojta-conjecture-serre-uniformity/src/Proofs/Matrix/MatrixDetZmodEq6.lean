module
public import Proofs.MvPolynomial.MvpolyPolyMatrix126

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma det_eq_of_matrix_zmod_lem_3 (a b X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixTraceZmodDef_2 (a * X * b) (a * Y * b) = a.det * b.det * matrixTraceZmodDef_2 X Y := by
  simp only [matrixTraceZmodDef_2, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

private lemma det_eq_of_matrix_zmod_lem_2 (a b X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (a * X * b).det = a.det * b.det * X.det := by
  rw [det_mul, det_mul]; ring

private lemma matrix_eq_of_zmod_lem_13 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixTraceZmodDef_2 X.adjugate Y.adjugate = matrixTraceZmodDef_2 X Y := by
  simp only [matrixTraceZmodDef_2, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

private lemma matrix_det_eq_of_zmod_lem (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : X.adjugate.det = X.det := by
  rw [det_adjugate]; simp

omit [Fact p.Prime] in
private lemma matrix_zmod_lem_9 : Function.Involutive (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.adjugate) := by
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

private lemma matrix_zmod_bijective_lem_2 (a b : GL (Fin 2) (ZMod p)) :
    Function.Bijective (fun Y : Matrix (Fin 2) (Fin 2) (ZMod p) => (a : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * (b : Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  refine ⟨fun Y Z h => ?_, fun Y => ⟨((a⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * ((b⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)), ?_⟩⟩
  · have := congrArg (fun W => ((a⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * W * ((b⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))) h
    simpa [mul_assoc] using this
  · simp [mul_assoc]

theorem AuxNs596.aux_lem_39 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hF : AuxNs596 F A c) (a b : GL (Fin 2) (ZMod p))
    (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) :
    AuxNs596 (fun X => F ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) A (fun m X => c m ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := hF ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))
  refine ⟨h1, h2, fun m hm => h3 m ?_⟩
  rwa [det_eq_of_matrix_zmod_lem_2, hab, one_mul]

private lemma matrix_zmod_eq_of_det_lem_2 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a b : GL (Fin 2) (ZMod p))
    (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodComplexDef_13 f ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p))) = matrixZmodComplexDef_13 (fun Y => f ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) X := by
  unfold matrixZmodComplexDef_13
  congr 1
  refine (Fintype.sum_bijective _ (matrix_zmod_bijective_lem_2 a b) _ _ fun Y => ?_).symm
  rw [det_eq_of_matrix_zmod_lem_3, hab, one_mul]

private lemma matrix_eq_of_zmod_complex_lem (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodComplexDef_13 f X.adjugate = matrixZmodComplexDef_13 (fun Y => f Y.adjugate) X := by
  unfold matrixZmodComplexDef_13
  congr 1
  refine (Fintype.sum_bijective _ matrix_zmod_lem_9.bijective _ _ fun Y => ?_).symm
  rw [matrix_eq_of_zmod_lem_13]

theorem AuxNs6511.aux_lem_39 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : AuxNs6511 F)
    (a b : GL (Fin 2) (ZMod p)) (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) :
    AuxNs6511 (fun X => F ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) := by
  obtain ⟨⟨⟨A, c, hc⟩, hS⟩, A', d, c', hd, hc', hq⟩ := hF
  refine ⟨⟨⟨A, _, hc.aux_lem_39 a b hab⟩, fun X τ => ?_⟩, A', d, _, hd, hc'.aux_lem_39 a b hab,
    fun m X => hq m _⟩
  exact (hS _ τ).trans (matrix_zmod_eq_of_det_lem_2 (fun Y => F Y τ) a b hab X)

theorem AuxNs596.matrix_of_zmod_complex_lem_2 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hF : AuxNs596 F A c) :
    AuxNs596 (fun X => F X.adjugate) A (fun m X => c m X.adjugate) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := hF X.adjugate
  refine ⟨h1, h2, fun m hm => h3 m ?_⟩
  rwa [matrix_det_eq_of_zmod_lem]

theorem AuxNs6511.matrix_of_zmod_complex_lem_2 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : AuxNs6511 F) :
    AuxNs6511 (fun X => F X.adjugate) := by
  obtain ⟨⟨⟨A, c, hc⟩, hS⟩, A', d, c', hd, hc', hq⟩ := hF
  refine ⟨⟨⟨A, _, hc.matrix_of_zmod_complex_lem_2⟩, fun X τ => ?_⟩, A', d, _, hd, hc'.matrix_of_zmod_complex_lem_2,
    fun m X => hq m _⟩
  exact (hS _ τ).trans (matrix_eq_of_zmod_complex_lem (fun Y => F Y τ) X)

end AuxNs3019
