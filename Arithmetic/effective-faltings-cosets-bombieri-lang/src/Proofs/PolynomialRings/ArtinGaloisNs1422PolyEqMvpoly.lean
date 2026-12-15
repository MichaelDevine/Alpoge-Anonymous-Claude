module
public import Proofs.PolynomialRings.ArtinGaloisNs1422MvpolyPolyIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422

open MvPolynomial

namespace PolynomialRingsNs238

theorem poly_eq_of_mvpoly_lem_148 {K : Type} [Field K] {q : ℕ} (r : MvPolynomial (Fin q) K) :
    finSuccEquiv K q (rename Fin.succ r) = Polynomial.C r := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, ← algebraMap_eq, AlgEquiv.commutes]
    rfl
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

theorem nat_deg_le_of_mvpoly_poly_lem_22 {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (hf : f.IsHomogeneous m) : (finSuccEquiv K q f).natDegree ≤ m := by
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree f 0).trans hf.totalDegree_le

end PolynomialRingsNs238

open PolynomialRingsNs238 in
theorem polynomial_rings_eq_lem_498 : PolynomialRingsNs238 := by
  intro K _ q m f g hm hf hg
  obtain ⟨a, b, -, -, hab⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (finSuccEquiv K q f)
    (finSuccEquiv K q g) (nat_deg_le_of_mvpoly_poly_lem_22 hf) (nat_deg_le_of_mvpoly_poly_lem_22 hg) (Or.inl hm.ne')
  have key : f * (finSuccEquiv K q).symm a + g * (finSuccEquiv K q).symm b = rename Fin.succ (mvpolyPolyMvpolyDef_388 m f g) := by
    apply (finSuccEquiv K q).injective
    rw [poly_eq_of_mvpoly_lem_148, map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, hab]
    rfl
  rw [← key]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

end Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422
