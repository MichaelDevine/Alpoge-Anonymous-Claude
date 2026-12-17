module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField4

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs3397

open Matrix MvPolynomial

namespace AuxNs5839

variable {p : ℕ}

private theorem aux_injective_lem_3 {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : IsUnit g) :
    Function.Injective (· ᵥ* g) := by
  intro x y hxy
  have aux_sym_6395 : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg
  have h := congrArg (· ᵥ* g⁻¹) hxy
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv g aux_sym_6395] using h

private theorem eq_of_matrix_lem_798 (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) :
    (m * g) i = m i ᵥ* g := by
  funext j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

private theorem eq_of_matrix_zmod_lem_17 (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : Fin 2 → ZMod 2) (v : Fin 2 → ZMod p) :
    matrixZmodDef_7 g ∘ zmodDef_179 h v = zmodDef_179 h (v ᵥ* g) := by
  funext i
  fin_cases i <;> rfl

private theorem eq_of_mvpoly_matrix_lem_5 (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : Fin 2 → ZMod 2)
    (v : Fin 2 → ZMod p) (P : MvPolynomial (Fin 3) ℤ) :
    rename (matrixZmodDef_7 g) (rename (zmodDef_179 h v) P) = rename (zmodDef_179 h (v ᵥ* g)) P := by
  rw [rename_rename, eq_of_matrix_zmod_lem_17]

end AuxNs5839

open AuxNs5839 in
theorem aux_lem_33245 : AuxNs5839 := by
  intro p _ Q N S b a k g hg hS
  have hinj := aux_injective_lem_3 hg
  obtain ⟨u, rfl⟩ := hg
  unfold mvpolyMatrixZmodDef_3
  rw [map_sum]
  apply Fintype.sum_equiv (Units.mulRight u)
  intro m
  simp only [Units.mulRight_apply, map_mul, map_sum, map_sub, map_pow, map_natCast, map_ofNat,
    algHom_C, rename_X, eq_of_mvpoly_matrix_lem_5, eq_of_matrix_lem_798]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hS i m, Finset.sum_image fun x _ y _ hxy => hinj hxy]
  rfl
end AuxNs3019.AuxNs6114.AuxNs3397
