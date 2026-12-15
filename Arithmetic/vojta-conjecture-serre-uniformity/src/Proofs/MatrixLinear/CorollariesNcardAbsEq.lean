module

public import Proofs.CombinatoricsGraph.CorollariesZmod406
public import Proofs.MatrixLinear.CorollariesDetEqMatrix
public import Proofs.PolynomialRings.CorollariesZmodEqZero
public import Proofs.MatrixLinear.CorollariesMatrixDetEqPart2

@[expose] public section

namespace Corollaries

variable {p : ℕ} [Fact p.Prime]

theorem ncard_abs_eq_of_zmod_lem {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) (hp : ¬ p ∣ orderOf g) :
    {x | zmodDef_406 p g x = x}.ncard = 2 := by
  set f := algebraMap (ZMod p) (GaloisField p 2)
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := (g : Matrix (Fin 2) (Fin 2) (ZMod p))
  set G := Matrix.GeneralLinearGroup.map f g
  have hG : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f.mapMatrix M := rfl
  have matrix_linear_mem_lem_1702 : Matrix.trace (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f M.trace := by
    rw [hG]; simp [Matrix.trace_fin_two]
  have diff_det_eq_of_matrix_lem_6 : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)).det = f M.det := by
    rw [hG, RingHom.map_det]
  have h_discr_abs_lt_hyp : M.trace ^ 2 - 4 * M.det ≠ 0 := by
    intro h
    apply matrix_det_zmod_ne_zero_lem_10 hg hp
    rw [Matrix.det_fin_two]
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace_fin_two]
    simp
    linear_combination -h
  obtain ⟨z, hz⟩ := zmod_eq_zero_lem_4 (p := p) (-M.trace) M.det
  have key := matrix_ncard_eq_of_det_lem G ⟨z, by rw [matrix_linear_mem_lem_1702, diff_det_eq_of_matrix_lem_6]; simpa [sub_eq_add_neg] using hz⟩
    (by
      rw [matrix_linear_mem_lem_1702, diff_det_eq_of_matrix_lem_6]
      intro h
      apply h_discr_abs_lt_hyp
      apply f.injective
      simpa [map_sub, map_mul, map_pow, map_ofNat] using h)
  exact key

end Corollaries
