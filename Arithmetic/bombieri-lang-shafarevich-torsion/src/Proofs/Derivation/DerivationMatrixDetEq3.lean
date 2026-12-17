module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1241
open aux_sym_5167.aux_sym_6953.Dual

variable [Algebra aux_sym_7787 ℂ]

theorem of_derivation_lem_118 {Φ : Type} [Field Φ] {g : ℕ} (l : Φ →+* ℂ) (f₁ f₂ : Φ) (y z : Fin g → Φ)
    (D E : Fin g → Derivation aux_sym_7787 ℂ ℂ) (hD : ∀ k j, D k (l (z j)) = 0)
    (hE : ∀ k j, E k (l (z j)) = if k = j then 1 else 0) :
    aux_sym_42 (f₁ * f₂) (Fin.append y z) l (Fin.append D E) = l f₂ * aux_sym_42 f₁ y l D := by
  unfold aux_sym_42
  have hM : (Matrix.of fun k j => (Fin.append D E) k (l (Fin.append y z j))).det =
      (Matrix.of fun k j => D k (l (y j))).det := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    have hB : (Matrix.of fun k j => (Fin.append D E) k (l (Fin.append y z j))).submatrix
        finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (Matrix.of fun k j => D k (l (y j))) 0
          (Matrix.of fun k j => E k (l (y j))) 1 := by
      ext (i | i) (j | j) <;>
        simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.append_left, Fin.append_right, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, Matrix.one_apply, hD, hE]
    rw [hB, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [hM, map_mul]
  ring

end aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1241
