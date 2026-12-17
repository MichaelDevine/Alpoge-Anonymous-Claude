module

public import Proofs.Matrix.MatrixAlgHomZmod2
public import Proofs.Matrix.MatrixDetTraceEq17
public import Proofs.Polynomial.PolyFinrankAlgHomEqZero
public import Proofs.Matrix.MatrixDetTraceEq20

@[expose] public section

namespace AuxNs3019

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_subgroup_zmod_lem_2 {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) (hp : ¬ p ∣ orderOf g) :
    {x | matrixAlgHomZmodDef_6 p g x = x}.ncard = 2 := by
  set f := algebraMap (ZMod p) (GaloisField p 2)
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := (g : Matrix (Fin 2) (Fin 2) (ZMod p))
  set G := Matrix.GeneralLinearGroup.map f g
  have hG : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f.mapMatrix M := rfl
  have aux_sym_6778 : Matrix.trace (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f M.trace := by
    rw [hG]; simp [Matrix.trace_fin_two]
  have aux_sym_6395 : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)).det = f M.det := by
    rw [hG, RingHom.map_det]
  have h_step_804 : M.trace ^ 2 - 4 * M.det ≠ 0 := by
    intro h
    apply matrix_det_ne_zero_of_subgroup_lem_2 hg hp
    rw [Matrix.det_fin_two]
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace_fin_two]
    simp
    linear_combination -h
  obtain ⟨z, hz⟩ := alg_hom_zmod_eq_zero_lem (p := p) (-M.trace) M.det
  have key := matrix_eq_of_det_trace_lem G ⟨z, by rw [aux_sym_6778, aux_sym_6395]; simpa [sub_eq_add_neg] using hz⟩
    (by
      rw [aux_sym_6778, aux_sym_6395]
      intro h
      apply h_step_804
      apply f.injective
      simpa [map_sub, map_mul, map_pow, map_ofNat] using h)
  exact key

end AuxNs3019
