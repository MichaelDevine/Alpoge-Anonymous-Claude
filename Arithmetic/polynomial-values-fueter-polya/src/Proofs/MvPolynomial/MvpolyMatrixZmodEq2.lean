module
public import Proofs.Matrix.MatrixDetPrimeEq2
public import Proofs.Matrix.MatrixComplexOptionEqZero

@[expose] public section
namespace AuxNs3019

open UpperHalfPlane MvPolynomial
open scoped MatrixGroups

private theorem aux_eq_lem_6163 (p : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    (M * N).map ((↑) : ℤ → ZMod p) = M.map ((↑) : ℤ → ZMod p) * N.map ((↑) : ℤ → ZMod p) :=
  Matrix.map_mul (f := Int.castRingHom (ZMod p))

private def matrixZmodDef_11 (p : ℕ) (g : SL(2, ℤ)) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun v := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v
  invFun v := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec v
  left_inv v := by
    simp only [Matrix.mulVec_mulVec, ← aux_eq_lem_6163, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp
  right_inv v := by
    simp only [Matrix.mulVec_mulVec, ← aux_eq_lem_6163, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp

private theorem matrix_zmod_eq_lem_14 (p : ℕ) (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    matrixZmodDef_11 p g v = (g.1.map ((↑) : ℤ → ZMod p)).mulVec v := rfl

private theorem zmod_finset_ne_zero_lem {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p]
    (g : SL(2, ℤ)) (f : (Fin 2 → ZMod p) → M) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f (matrixZmodDef_11 p g a) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f a := by
  refine Finset.sum_equiv (matrixZmodDef_11 p g) (fun a => ?_) (fun _ _ => rfl)
  have h0 : matrixZmodDef_11 p g 0 = 0 := by simp [matrix_zmod_eq_lem_14]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr ⟨fun h => by rw [h, h0], fun h => (matrixZmodDef_11 p g).injective (h.trans h0.symm)⟩

theorem mvpoly_matrix_of_prime_lem (hW : matrixZmodDef_19) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    (g : SL(2, ℤ)) (τ : ℍ) :
    mvpolyMatrixZmodDef_4 k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (mvpolyMatrixZmodDef_4 k p l τ) := by
  obtain ⟨e, he⟩ := option_eq_of_prime_lem l hl g
  change _ = rename (Option.map (matrixZmodDef_11 p g)) _
  simp only [mvpolyMatrixZmodDef_4]
  rw [map_sub (rename (R := ℂ) (Option.map (matrixZmodDef_11 p g))),
    map_mul (rename (R := ℂ) (Option.map (matrixZmodDef_11 p g)))]
  congr 1
  · rw [map_prod]
    refine Fintype.prod_equiv e _ _ fun B => ?_
    obtain ⟨γ, hγ⟩ := he B
    rw [map_sub (rename (R := ℂ) (Option.map (matrixZmodDef_11 p g))), rename_X, Option.map_none, map_sum,
      ← zmod_finset_ne_zero_lem p g]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul (rename (R := ℂ) (Option.map (matrixZmodDef_11 p g))), rename_X, rename_C, Option.map_some,
      matrix_zmod_eq_lem_14]
    congr 2
    rw [eq_of_option_lem_72 hl.pos hγ, Matrix.mulVec_mulVec, ← aux_eq_lem_6163, hγ,
      aux_eq_lem_6163, ← Matrix.mulVec_mulVec]
    exact congrArg _ (hW k p γ _ _)
  · congr 1
    · rw [map_sub (rename (R := ℂ) (Option.map (matrixZmodDef_11 p g))), rename_X, Option.map_none,
        map_sum, ← zmod_finset_ne_zero_lem p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (matrixZmodDef_11 p g))), rename_X, rename_C,
        Option.map_some, matrix_zmod_eq_lem_14]
      congr 2
      exact congrArg (fun z => (_ * z) ^ l) (hW k p g _ _)
    · rw [map_sub (rename (R := ℂ) (Option.map (matrixZmodDef_11 p g))),
        map_pow (rename (R := ℂ) (Option.map (matrixZmodDef_11 p g))), rename_X,
        Option.map_none, map_sum, ← zmod_finset_ne_zero_lem p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (matrixZmodDef_11 p g))),
        map_pow (rename (R := ℂ) (Option.map (matrixZmodDef_11 p g))), rename_X,
        rename_C, Option.map_some, matrix_zmod_eq_lem_14, ← Matrix.mulVec_smul]
      congr 2
      exact congrArg _ (hW k p g _ _)

end AuxNs3019
