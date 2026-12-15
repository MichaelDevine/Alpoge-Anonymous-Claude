module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace MatrixLinearNs158

theorem linear_recurrence_eq_of_separable_prod_lem {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    [IsAlgClosed E] [FiniteDimensional F L] [Algebra.IsSeparable F L] (pb : PowerBasis F L) (h : E → E) :
    ∏ σ : L →ₐ[F] E, h (σ pb.gen) = (((minpoly F pb.gen).aroots E).map h).prod := by
  classical
  have h_step_hyp_39696 : ((minpoly F pb.gen).aroots E).Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable F pb.gen))
  have mvpoly_poly_tot_deg_le_lem_206 : (((minpoly F pb.gen).aroots E).map h).prod = ∏ y ∈ ((minpoly F pb.gen).aroots E).toFinset, h y := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, h_step_hyp_39696.dedup]
  rw [mvpoly_poly_tot_deg_le_lem_206, Finset.prod_subtype ((minpoly F pb.gen).aroots E).toFinset (p := fun y => y ∈ (minpoly F pb.gen).aroots E)
      (fun y => Multiset.mem_toFinset) h]
  exact Fintype.prod_equiv pb.liftEquiv' _ _ fun σ => rfl

theorem poly_deriv_eq_of_separable_lem_2 {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) :
    Algebra.norm F (Polynomial.aeval pb.gen (minpoly F pb.gen).derivative) =
      (minpoly F pb.gen).resultant (minpoly F pb.gen).derivative pb.dim (pb.dim - 1) := by
  let E := AlgebraicClosure F
  apply (algebraMap F E).injective
  have h_step_hyp_18768 := (minpoly.monic pb.isIntegral_gen).map (algebraMap F E)
  have IsPolyCoeffNatDegLePred6 : ((minpoly F pb.gen).map (algebraMap F E)).natDegree = pb.dim := by
    rw [(minpoly.monic pb.isIntegral_gen).natDegree_map, pb.natDegree_minpoly]
  have h_finrank_le_hyp_42 : ((minpoly F pb.gen).map (algebraMap F E)).derivative.natDegree ≤ pb.dim - 1 := by
    rw [← IsPolyCoeffNatDegLePred6]; exact Polynomial.natDegree_derivative_le _
  rw [Algebra.norm_eq_prod_embeddings F E, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map, ← IsPolyCoeffNatDegLePred6,
    Polynomial.resultant_eq_prod_eval _ _ _ (IsPolyCoeffNatDegLePred6 ▸ h_finrank_le_hyp_42) (IsAlgClosed.splits _), h_step_hyp_18768.leadingCoeff, one_pow,
    one_mul, ← linear_recurrence_eq_of_separable_prod_lem pb]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← Polynomial.aeval_algHom_apply, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]

end MatrixLinearNs158

open MatrixLinearNs158

variable {E : ArtinGaloisNs758} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ArtinGaloisNs80
variable (M : ArtinGaloisNs80 g w)

attribute [local instance] mvpolyPolyDef_1236 mvpolyPolyDef_1294

def matrix_linear_eq_lem_10600 : MvPolynomial (Fin M.dim) ℤ :=
  M.minimal.resultant (Polynomial.derivative M.minimal) M.minimal.natDegree (M.minimal.natDegree - 1)

theorem mvpoly_poly_eq_lem_1652 : minpoly (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.mvpolyPolyDef_8.gen =
    M.minimal.map ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))).comp
      (map (algebraMap ℤ ℚ))) := by
  rw [mvpoly_poly_eq_lem_2, minpoly.isIntegrallyClosed_eq_field_fractions' _ M.mvpoly_poly_eq_lem_494, mvpoly_poly_eq_lem_1910,
    mvpolyPolyDef_350, Polynomial.map_map]

theorem mvpoly_poly_discr_eq_lem : Algebra.discr (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.mvpolyPolyDef_8.basis =
    (-1) ^ (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) *
      (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) - 1) / 2) *
      algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
        (map (algebraMap ℤ ℚ) M.matrix_linear_eq_lem_10600) := by
  rw [Algebra.discr_powerBasis_eq_norm, poly_deriv_eq_of_separable_lem_2, mvpoly_poly_eq_lem_1652,
    Polynomial.derivative_map, Polynomial.resultant_map_map, mvpoly_poly_nat_deg_eq_lem]
  rfl

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 : M.matrix_linear_eq_lem_10600 ≠ 0 := by
  intro h
  have h1 := Algebra.discr_not_zero_of_basis (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.mvpolyPolyDef_8.basis
  rw [mvpoly_poly_discr_eq_lem, h, map_zero, map_zero, mul_zero] at h1
  exact h1 rfl

theorem linear_recurrence_mem_of_mvpoly_poly_lem_2 {x : gen w} (hx : IsIntegral (MvPolynomial (Fin M.dim) ℚ) x) :
    map (algebraMap ℤ ℚ) M.matrix_linear_eq_lem_10600 • x ∈ M.order := by
  have h := Algebra.discr_mul_isIntegral_mem_adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ))
    (R := MvPolynomial (Fin M.dim) ℚ) (B := M.mvpolyPolyDef_8) (by rw [mvpoly_poly_eq_lem_2]; exact M.mvpoly_poly_eq_lem_494) hx
  rw [mvpoly_poly_eq_lem_2] at h
  set e := Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) *
    (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) - 1) / 2
  have key : map (algebraMap ℤ ℚ) M.matrix_linear_eq_lem_10600 • x = ((-1) ^ e : MvPolynomial (Fin M.dim) ℚ) •
      (Algebra.discr (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.mvpolyPolyDef_8.basis • x) := by
    rw [mvpoly_poly_discr_eq_lem]
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply (MvPolynomial (Fin M.dim) ℚ)
      (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w), map_mul, map_pow, map_neg, map_one]
    have h2 : ((-1 : gen w) ^ e) * ((-1) ^ e) = 1 := by rw [← mul_pow]; simp
    rw [← mul_assoc, ← mul_assoc, h2, one_mul]
  rw [key]
  exact Subalgebra.smul_mem _ h _

end ArtinGaloisNs80
end Arithmetic2.ArtinGaloisNs1256
