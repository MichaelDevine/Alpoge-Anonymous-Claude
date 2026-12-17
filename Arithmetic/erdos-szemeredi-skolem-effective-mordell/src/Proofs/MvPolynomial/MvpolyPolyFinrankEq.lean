module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero12

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs523

theorem alg_hom_prod_eq_lem_3 {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    [IsAlgClosed E] [FiniteDimensional F L] [Algebra.IsSeparable F L] (pb : PowerBasis F L) (h : E → E) :
    ∏ σ : L →ₐ[F] E, h (σ pb.gen) = (((minpoly F pb.gen).aroots E).map h).prod := by
  classical
  have h_step_35044 : ((minpoly F pb.gen).aroots E).Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable F pb.gen))
  have aux_sym_8200 : (((minpoly F pb.gen).aroots E).map h).prod = ∏ y ∈ ((minpoly F pb.gen).aroots E).toFinset, h y := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, h_step_35044.dedup]
  rw [aux_sym_8200, Finset.prod_subtype ((minpoly F pb.gen).aroots E).toFinset (p := fun y => y ∈ (minpoly F pb.gen).aroots E)
      (fun y => Multiset.mem_toFinset) h]
  exact Fintype.prod_equiv pb.liftEquiv' _ _ fun σ => rfl

theorem poly_norm_lem {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) :
    Algebra.norm F (Polynomial.aeval pb.gen (minpoly F pb.gen).derivative) =
      (minpoly F pb.gen).resultant (minpoly F pb.gen).derivative pb.dim (pb.dim - 1) := by
  let E := AlgebraicClosure F
  apply (algebraMap F E).injective
  have h_step_16576 := (minpoly.monic pb.isIntegral_gen).map (algebraMap F E)
  have aux_sym_8921 : ((minpoly F pb.gen).map (algebraMap F E)).natDegree = pb.dim := by
    rw [(minpoly.monic pb.isIntegral_gen).natDegree_map, pb.natDegree_minpoly]
  have h_step_13311 : ((minpoly F pb.gen).map (algebraMap F E)).derivative.natDegree ≤ pb.dim - 1 := by
    rw [← aux_sym_8921]; exact Polynomial.natDegree_derivative_le _
  rw [Algebra.norm_eq_prod_embeddings F E, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map, ← aux_sym_8921,
    Polynomial.resultant_eq_prod_eval _ _ _ (aux_sym_8921 ▸ h_step_13311) (IsAlgClosed.splits _), h_step_16576.leadingCoeff, one_pow,
    one_mul, ← alg_hom_prod_eq_lem_3 pb]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← Polynomial.aeval_algHom_apply, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]

end AuxNs523

open AuxNs523

variable {E : AuxNs1828} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace AuxNs400
variable (M : AuxNs400 g w)

attribute [local instance] mvpolyAevalDef_96 mvpolyLocalizationDef_7

def aux_sym_8326 : MvPolynomial (Fin M.dim) ℤ :=
  M.minimal.resultant (Polynomial.derivative M.minimal) M.minimal.natDegree (M.minimal.natDegree - 1)

theorem mvpoly_localization_lem_7 : minpoly (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.mvpolyLocalizationDef.gen =
    M.minimal.map ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))).comp
      (map (algebraMap ℤ ℚ))) := by
  rw [aux_eq_lem_39, minpoly.isIntegrallyClosed_eq_field_fractions' _ M.mvpoly_lem_60, mvpoly_eq_lem_173,
    mvpolyPolyAlgHomDef_11, Polynomial.map_map]

theorem aux_sym_9128 : Algebra.discr (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.mvpolyLocalizationDef.basis =
    (-1) ^ (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) *
      (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) - 1) / 2) *
      algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
        (map (algebraMap ℤ ℚ) M.aux_sym_8326) := by
  rw [Algebra.discr_powerBasis_eq_norm, poly_norm_lem, mvpoly_localization_lem_7,
    Polynomial.derivative_map, Polynomial.resultant_map_map, poly_eq_lem]
  rfl

theorem aux_ne_zero_lem_217 : M.aux_sym_8326 ≠ 0 := by
  intro h
  have h1 := Algebra.discr_not_zero_of_basis (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.mvpolyLocalizationDef.basis
  rw [aux_sym_9128, h, map_zero, map_zero, mul_zero] at h1
  exact h1 rfl

theorem alg_hom_mem_of_mvpoly_lem_2 {x : gen w} (hx : IsIntegral (MvPolynomial (Fin M.dim) ℚ) x) :
    map (algebraMap ℤ ℚ) M.aux_sym_8326 • x ∈ M.order := by
  have h := Algebra.discr_mul_isIntegral_mem_adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ))
    (R := MvPolynomial (Fin M.dim) ℚ) (B := M.mvpolyLocalizationDef) (by rw [aux_eq_lem_39]; exact M.mvpoly_lem_60) hx
  rw [aux_eq_lem_39] at h
  set e := Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) *
    (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) - 1) / 2
  have key : map (algebraMap ℤ ℚ) M.aux_sym_8326 • x = ((-1) ^ e : MvPolynomial (Fin M.dim) ℚ) •
      (Algebra.discr (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.mvpolyLocalizationDef.basis • x) := by
    rw [aux_sym_9128]
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply (MvPolynomial (Fin M.dim) ℚ)
      (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w), map_mul, map_pow, map_neg, map_one]
    have h2 : ((-1 : gen w) ^ e) * ((-1) ^ e) = 1 := by rw [← mul_pow]; simp
    rw [← mul_assoc, ← mul_assoc, h2, one_mul]
  rw [key]
  exact Subalgebra.smul_mem _ h _

end AuxNs400
end aux_sym_5167.AuxNs2876
