module
public import Proofs.CombinatoricsGraph.CorollariesZmodEqZero

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma det_eq_of_matrix_lem_46 (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2] at h
  simpa [RingHom.mapMatrix_apply] using h.symm

private lemma zmod_eq_lem_410 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate = 1 := by
  rw [mul_adjugate, det_eq_of_matrix_lem_46, one_smul]

private lemma zmod_eq_lem_430 (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [adjugate_mul, det_eq_of_matrix_lem_46, one_smul]

private def zmodDef_252 (g : SL(2, ℤ)) : GL (Fin 2) (ZMod p) :=
  ⟨g.1.map ((↑) : ℤ → ZMod p), (g.1.map ((↑) : ℤ → ZMod p)).adjugate,
    zmod_eq_lem_410 g, zmod_eq_lem_430 g⟩

private lemma zmod_eq_lem_314 (hW : IsPrimeZmodEqPred4) (i : Fin 3) (g : SL(2, ℤ)) (u : Fin 2 → ZMod p)
    (τ : ℍ) :
    absZmodDef_24 i p u (g • τ) =
      absZmodDef_24 i p ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ := by
  have h := hW i p g ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ
  rwa [mulVec_mulVec, zmod_eq_lem_410, one_mulVec] at h

private lemma zmod_eq_of_mvpoly_poly_lem (hW : IsPrimeZmodEqPred4)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (g : SL(2, ℤ)) (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    mvpolyPolyDef_900 f Y₀ k Y (g • τ) = mvpolyPolyDef_900 f Y₀ k (Y * g.1.map ((↑) : ℤ → ZMod p)) τ := by
  unfold mvpolyPolyDef_900
  refine Fintype.sum_equiv (Equiv.mulRight (zmodDef_252 g)) _ _ fun h => ?_
  have zmodDef_48 : ((Equiv.mulRight (zmodDef_252 g) h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      (h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p) := rfl
  rw [zmodDef_48]
  have hiff : Y * g.1.map ((↑) : ℤ → ZMod p) = Y₀ * ((h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p)) ↔ Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    refine ⟨fun e => ?_, fun e => by rw [e, Matrix.mul_assoc]⟩
    calc Y = Y * g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate := by
          rw [Matrix.mul_assoc, zmod_eq_lem_410, Matrix.mul_one]
      _ = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [e, Matrix.mul_assoc, Matrix.mul_assoc, zmod_eq_lem_410, Matrix.mul_one]
  simp only [hiff, det_mul, det_eq_of_matrix_lem_46, mul_one]
  split_ifs
  · congr 1
    refine congrArg (fun φ => MvPolynomial.aeval φ f) (funext fun core_arithmetic_iff_lem_206 => ?_)
    rw [zmod_eq_lem_314 hW, adjugate_mul_distrib, mulVec_mulVec]
  · rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1134 (hW : IsPrimeZmodEqPred4)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    mvpolyPolyDef_270 f Y₀ k X (ModularGroup.S • τ) =
      matrixZmodDef_8 (fun Y => mvpolyPolyDef_270 f Y₀ k Y τ) X :=
  combinatorics_graph_eq_of_matrix_zmod_lem_10 (fun Y τ => mvpolyPolyDef_900 f Y₀ k Y τ)
    (fun Y τ => zmod_eq_of_mvpoly_poly_lem hW f Y₀ k ModularGroup.S Y τ) X τ

theorem det_zmod_eq_of_mvpoly_poly_lem (hW : IsPrimeZmodEqPred4)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    mvpolyPolyDef_270 f Y₀ k X (ModularGroup.T • τ) =
      ZMod.stdAddChar (-X.det) * mvpolyPolyDef_270 f Y₀ k X τ :=
  det_zmod_eq_of_matrix_lem_4 (fun Y τ => mvpolyPolyDef_900 f Y₀ k Y τ)
    (fun Y τ => zmod_eq_of_mvpoly_poly_lem hW f Y₀ k ModularGroup.T Y τ) X τ

end Corollaries
