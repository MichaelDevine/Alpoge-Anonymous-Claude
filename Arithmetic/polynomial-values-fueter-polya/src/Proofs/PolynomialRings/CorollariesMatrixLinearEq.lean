module
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart4
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart5

@[expose] public section
namespace Corollaries

open UpperHalfPlane MvPolynomial
open scoped MatrixGroups

private theorem matrix_linear_eq_of_matrix_lem_536 (p : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    (M * N).map ((↑) : ℤ → ZMod p) = M.map ((↑) : ℤ → ZMod p) * N.map ((↑) : ℤ → ZMod p) :=
  Matrix.map_mul (f := Int.castRingHom (ZMod p))

private def zmodDef_74 (p : ℕ) (g : SL(2, ℤ)) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun v := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v
  invFun v := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec v
  left_inv v := by
    simp only [Matrix.mulVec_mulVec, ← matrix_linear_eq_of_matrix_lem_536, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp
  right_inv v := by
    simp only [Matrix.mulVec_mulVec, ← matrix_linear_eq_of_matrix_lem_536, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp

private theorem zmod_eq_lem_502 (p : ℕ) (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    zmodDef_74 p g v = (g.1.map ((↑) : ℤ → ZMod p)).mulVec v := rfl

private theorem sum_zmod_ne_zero_lem {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p]
    (g : SL(2, ℤ)) (f : (Fin 2 → ZMod p) → M) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f (zmodDef_74 p g a) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f a := by
  refine Finset.sum_equiv (zmodDef_74 p g) (fun a => ?_) (fun _ _ => rfl)
  have h0 : zmodDef_74 p g 0 = 0 := by simp [zmod_eq_lem_502]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr ⟨fun h => by rw [h, h0], fun h => (zmodDef_74 p g).injective (h.trans h0.symm)⟩

theorem mvpoly_poly_eq_of_prime_lem_22 (hW : IsPrimeZmodEqPred4) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    (g : SL(2, ℤ)) (τ : ℍ) :
    mvpolyPolyZmodDef k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (mvpolyPolyZmodDef k p l τ) := by
  obtain ⟨e, he⟩ := matrix_linear_eq_of_prime_lem_6 l hl g
  change _ = rename (Option.map (zmodDef_74 p g)) _
  simp only [mvpolyPolyZmodDef]
  rw [map_sub (rename (R := ℂ) (Option.map (zmodDef_74 p g))),
    map_mul (rename (R := ℂ) (Option.map (zmodDef_74 p g)))]
  congr 1
  · rw [map_prod]
    refine Fintype.prod_equiv e _ _ fun B => ?_
    obtain ⟨γ, hγ⟩ := he B
    rw [map_sub (rename (R := ℂ) (Option.map (zmodDef_74 p g))), rename_X, Option.map_none, map_sum,
      ← sum_zmod_ne_zero_lem p g]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul (rename (R := ℂ) (Option.map (zmodDef_74 p g))), rename_X, rename_C, Option.map_some,
      zmod_eq_lem_502]
    congr 2
    rw [matrix_linear_eq_lem_10536 hl.pos hγ, Matrix.mulVec_mulVec, ← matrix_linear_eq_of_matrix_lem_536, hγ,
      matrix_linear_eq_of_matrix_lem_536, ← Matrix.mulVec_mulVec]
    exact congrArg _ (hW k p γ _ _)
  · congr 1
    · rw [map_sub (rename (R := ℂ) (Option.map (zmodDef_74 p g))), rename_X, Option.map_none,
        map_sum, ← sum_zmod_ne_zero_lem p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (zmodDef_74 p g))), rename_X, rename_C,
        Option.map_some, zmod_eq_lem_502]
      congr 2
      exact congrArg (fun z => (_ * z) ^ l) (hW k p g _ _)
    · rw [map_sub (rename (R := ℂ) (Option.map (zmodDef_74 p g))),
        map_pow (rename (R := ℂ) (Option.map (zmodDef_74 p g))), rename_X,
        Option.map_none, map_sum, ← sum_zmod_ne_zero_lem p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (zmodDef_74 p g))),
        map_pow (rename (R := ℂ) (Option.map (zmodDef_74 p g))), rename_X,
        rename_C, Option.map_some, zmod_eq_lem_502, ← Matrix.mulVec_smul]
      congr 2
      exact congrArg _ (hW k p g _ _)

end Corollaries
