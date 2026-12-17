module
public import Proofs.Matrix.MatrixDetZmodEqZero

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma det_eq_lem_14 (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2] at h
  simpa [RingHom.mapMatrix_apply] using h.symm

private lemma matrix_zmod_eq_lem_9 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate = 1 := by
  rw [mul_adjugate, det_eq_lem_14, one_smul]

private lemma matrix_zmod_eq_lem_11 (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [adjugate_mul, det_eq_lem_14, one_smul]

private def matrixZmodDef_31 (g : SL(2, ℤ)) : GL (Fin 2) (ZMod p) :=
  ⟨g.1.map ((↑) : ℤ → ZMod p), (g.1.map ((↑) : ℤ → ZMod p)).adjugate,
    matrix_zmod_eq_lem_9 g, matrix_zmod_eq_lem_11 g⟩

private lemma zmod_lem_43 (hW : matrixZmodDef_19) (i : Fin 3) (g : SL(2, ℤ)) (u : Fin 2 → ZMod p)
    (τ : ℍ) :
    zmodComplexDef_17 i p u (g • τ) =
      zmodComplexDef_17 i p ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ := by
  have h := hW i p g ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ
  rwa [mulVec_mulVec, matrix_zmod_eq_lem_9, one_mulVec] at h

private lemma zmod_eq_of_mvpoly_matrix_lem (hW : matrixZmodDef_19)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (g : SL(2, ℤ)) (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    mvpolyMatrixDetDef_19 f Y₀ k Y (g • τ) = mvpolyMatrixDetDef_19 f Y₀ k (Y * g.1.map ((↑) : ℤ → ZMod p)) τ := by
  unfold mvpolyMatrixDetDef_19
  refine Fintype.sum_equiv (Equiv.mulRight (matrixZmodDef_31 g)) _ _ fun h => ?_
  have aux_sym_1515 : ((Equiv.mulRight (matrixZmodDef_31 g) h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      (h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p) := rfl
  rw [aux_sym_1515]
  have hiff : Y * g.1.map ((↑) : ℤ → ZMod p) = Y₀ * ((h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p)) ↔ Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    refine ⟨fun e => ?_, fun e => by rw [e, Matrix.mul_assoc]⟩
    calc Y = Y * g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate := by
          rw [Matrix.mul_assoc, matrix_zmod_eq_lem_9, Matrix.mul_one]
      _ = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [e, Matrix.mul_assoc, Matrix.mul_assoc, matrix_zmod_eq_lem_9, Matrix.mul_one]
  simp only [hiff, det_mul, det_eq_lem_14, mul_one]
  split_ifs
  · congr 1
    refine congrArg (fun φ => MvPolynomial.aeval φ f) (funext fun aux_sym_1850 => ?_)
    rw [zmod_lem_43 hW, adjugate_mul_distrib, mulVec_mulVec]
  · rfl

theorem of_mvpoly_matrix_lem_27 (hW : matrixZmodDef_19)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    mvpolyMatrixZmodDef_2 f Y₀ k X (ModularGroup.S • τ) =
      matrixZmodComplexDef_13 (fun Y => mvpolyMatrixZmodDef_2 f Y₀ k Y τ) X :=
  of_matrix_zmod_lem_6 (fun Y τ => mvpolyMatrixDetDef_19 f Y₀ k Y τ)
    (fun Y τ => zmod_eq_of_mvpoly_matrix_lem hW f Y₀ k ModularGroup.S Y τ) X τ

theorem det_zmod_of_mvpoly_lem (hW : matrixZmodDef_19)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    mvpolyMatrixZmodDef_2 f Y₀ k X (ModularGroup.T • τ) =
      ZMod.stdAddChar (-X.det) * mvpolyMatrixZmodDef_2 f Y₀ k X τ :=
  det_zmod_of_matrix_lem_2 (fun Y τ => mvpolyMatrixDetDef_19 f Y₀ k Y τ)
    (fun Y τ => zmod_eq_of_mvpoly_matrix_lem hW f Y₀ k ModularGroup.T Y τ) X τ

end AuxNs3019
