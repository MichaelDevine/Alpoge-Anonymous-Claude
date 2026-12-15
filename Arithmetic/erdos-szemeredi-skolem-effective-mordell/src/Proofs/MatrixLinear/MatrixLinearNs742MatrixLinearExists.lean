module
public import Proofs.MatrixLinear.MatrixLinearNs742SumStruct80

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs742

open Matrix

public theorem matrix_linear_exists_lem_914 : SumStruct80 := by
  intro E κ F _ k N col hN
  classical
  obtain ⟨I₀, hI₀⟩ : ∃ I₀, IsSubmoduleMatrixDetExistsPred2 N col I₀ ≠ 0 := by
    by_contra h
    exact hN.1 (funext fun I => by_contra fun h' => h ⟨I, h'⟩)
  refine ⟨I₀, hI₀, ?_⟩
  set A₀ : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => N (I₀ i) (col j) with hA₀
  have hA : A₀.det ≠ 0 := hI₀
  refine ⟨fun e => (fun j => N e (col j)) ᵥ* A₀⁻¹, fun e q => ?_⟩
  have h1 : IsSubmoduleMatrixDetExistsPred2 N (Fin.snoc col q) (Fin.snoc I₀ e) = 0 := congrFun (hN.2 _) _
  have h_step_hyp_9594 : (Matrix.of fun a b => N (Fin.snoc (α := fun _ => E) I₀ e a) (Fin.snoc (α := fun _ => κ) col q b)) =
      (Matrix.fromBlocks A₀ (Matrix.of fun i (_ : Fin 1) => N (I₀ i) q) (Matrix.of fun (_ : Fin 1) j => N e (col j))
        (Matrix.of fun _ _ => N e q)).reindex finSumFinEquiv finSumFinEquiv := by
    ext a b
    refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b <;>
      simp [Matrix.reindex_apply, hA₀]
  unfold IsSubmoduleMatrixDetExistsPred2 at h1
  rw [h_step_hyp_9594, Matrix.det_reindex_self] at h1
  letI : Invertible A₀.det := invertibleOfNonzero hA
  letI : Invertible A₀ := Matrix.invertibleOfDetInvertible A₀
  rw [Matrix.det_fromBlocks₁₁, Matrix.det_fin_one] at h1
  have h2 := (mul_eq_zero.mp h1).resolve_left hA
  rw [Matrix.invOf_eq_nonsing_inv] at h2
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply] at h2
  rw [sub_eq_zero] at h2
  rw [h2]
  simp only [vecMul, dotProduct, Finset.sum_mul]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs742
