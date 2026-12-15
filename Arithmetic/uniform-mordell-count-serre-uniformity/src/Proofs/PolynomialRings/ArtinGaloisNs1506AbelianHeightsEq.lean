module
public import Proofs.ArtinGalois.ArtinGaloisNs1506MvpolyPoly500

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506

open Matrix MvPolynomial

namespace PolynomialRingsNs1956

variable {p : ℕ}

private theorem abelian_heights_eq_of_inj_lem {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : IsUnit g) :
    Function.Injective (· ᵥ* g) := by
  intro x y hxy
  have diff_det_eq_of_matrix_lem_6 : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg
  have h := congrArg (· ᵥ* g⁻¹) hxy
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv g diff_det_eq_of_matrix_lem_6] using h

private theorem sum_eq_of_matrix_lem_266 (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) :
    (m * g) i = m i ᵥ* g := by
  funext j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

private theorem polynomial_rings_eq_of_matrix_zmod_lem (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : Fin 2 → ZMod 2) (v : Fin 2 → ZMod p) :
    mvpolyPolyDef_242 g ∘ mvpolyPolyMatrixDef_82 h v = mvpolyPolyMatrixDef_82 h (v ᵥ* g) := by
  funext i
  fin_cases i <;> rfl

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_316 (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : Fin 2 → ZMod 2)
    (v : Fin 2 → ZMod p) (P : MvPolynomial (Fin 3) ℤ) :
    rename (mvpolyPolyDef_242 g) (rename (mvpolyPolyMatrixDef_82 h v) P) = rename (mvpolyPolyMatrixDef_82 h (v ᵥ* g)) P := by
  rw [rename_rename, polynomial_rings_eq_of_matrix_zmod_lem]

end PolynomialRingsNs1956

open PolynomialRingsNs1956 in
theorem polynomial_rings_eq_lem_7392 : PolynomialRingsNs1956 := by
  intro p _ Q N S b a k g hg hS
  have hinj := abelian_heights_eq_of_inj_lem hg
  obtain ⟨u, rfl⟩ := hg
  unfold mvpolyPolyMvpolyDef_100
  rw [map_sum]
  apply Fintype.sum_equiv (Units.mulRight u)
  intro m
  simp only [Units.mulRight_apply, map_mul, map_sum, map_sub, map_pow, map_natCast, map_ofNat,
    algHom_C, rename_X, polynomial_rings_eq_of_mvpoly_poly_lem_316, sum_eq_of_matrix_lem_266]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hS i m, Finset.sum_image fun x _ y _ hxy => hinj hxy]
  rfl
end Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506
