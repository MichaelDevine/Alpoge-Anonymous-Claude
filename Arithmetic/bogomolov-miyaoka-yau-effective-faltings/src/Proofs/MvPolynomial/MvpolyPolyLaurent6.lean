import Proofs.Polynomial.PolyLaurentSubalgebraEq
import Proofs.Polynomial.PolyLaurentSubalgebraLe2

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

private def auxDef_3831 {g : ℕ} (C : AuxStruct209 ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem alg_hom_subalgebra_eq_lem_3 {A : Type} [CommRing A] [Algebra ℂ A] {x x' : A →ₐ[ℂ] ℂ} (h : x ≠ x') :
    Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (AlgHom.equalizer x x')) = (1 : ℕ) := by
  have aux_sym_5181 : Subalgebra.toSubmodule (AlgHom.equalizer x x') = LinearMap.ker (x.toLinearMap - x'.toLinearMap) := by
    ext y
    simp [sub_eq_zero]
  have aux_sym_8036 : x.toLinearMap - x'.toLinearMap ≠ 0 := fun e => h (AlgHom.toLinearMap_injective (sub_eq_zero.1 e))
  rw [aux_sym_5181, (LinearMap.quotKerEquivOfSurjective _ (LinearMap.surjective aux_sym_8036)).rank_eq]
  simp

private theorem aux_eq_lem_8915 (cl : AuxNs2638) (aux_sym_8265 : laurentSubalgebraComplexDef_3) {g k : ℕ} {C : AuxStruct209 ℂ g} (hC : C.AuxNs91)
    (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ} (h : ∀ j : Fin k, x (auxDef_3831 C j) = x' (auxDef_3831 C j)) :
    x = x' := by
  by_contra aux_sym_8036
  refine aux_sym_8036 (AlgHom.ext fun y => ?_)
  obtain ⟨y', hy', a, e⟩ := sum_eq_lem_676 cl aux_sym_8265 hC _ (alg_hom_subalgebra_eq_lem_3 aux_sym_8036) (k := k) (by omega)
    (by omega) y
  have e' : y = y' + ∑ j, a j • auxDef_3831 C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, laurent_eq_of_subalgebra_lem, auxDef_3831] using e)
  simp only [e', map_add, map_sum, map_smul, h, (AlgHom.mem_equalizer _ _ _).1 hy']

private def aux_decl_509 {g : ℕ} (C : AuxStruct209 ℂ g) (k : ℕ) (x x' : C.ring →ₐ[ℂ] ℂ) : MvPolynomial (Fin k) ℂ :=
  MvPolynomial.C (x (auxDef_3831 C k) - x' (auxDef_3831 C k)) +
    ∑ j : Fin k, MvPolynomial.C (x (auxDef_3831 C j) - x' (auxDef_3831 C j)) * MvPolynomial.X j

private theorem mvpoly_eval_eq_of_alg_hom_lem {g k : ℕ} {C : AuxStruct209 ℂ g} (x x' : C.ring →ₐ[ℂ] ℂ) (a : Fin k → ℂ) :
    MvPolynomial.eval a (aux_decl_509 C k x x') = x (auxDef_3831 C k) - x' (auxDef_3831 C k) +
      ∑ j : Fin k, (x (auxDef_3831 C j) - x' (auxDef_3831 C j)) * a j := by
  simp only [aux_decl_509, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem ne_zero_of_alg_hom_complex_lem_3 (cl : AuxNs2638) (aux_sym_8265 : laurentSubalgebraComplexDef_3) {g k : ℕ} {C : AuxStruct209 ℂ g} (hC : C.AuxNs91)
    (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ} (h : x ≠ x') : aux_decl_509 C k x x' ≠ 0 := fun e =>
  h (aux_eq_lem_8915 cl aux_sym_8265 hC hk fun j => by
    have h0 := mvpoly_eval_eq_of_alg_hom_lem x x' (0 : Fin k → ℂ)
    have h1 := mvpoly_eval_eq_of_alg_hom_lem x x' (Pi.single j 1 : Fin k → ℂ)
    rw [e, map_zero] at h0 h1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
    exact sub_eq_zero.1 (Eq.symm (by simpa [← h0, Pi.single_apply] using h1)))

theorem AuxNs2138 : auxDef_12611 := by
  classical
  intro cl aux_sym_8265 fl dl g k C B hC hB hk
  have hfin := aux_lem_19093 aux_sym_8265 fl dl (aux_sym_8265.1 g C hC) hB
  refine ⟨∏ p ∈ hfin.toFinset.offDiag, aux_decl_509 C k p.1 p.2, Finset.prod_ne_zero_iff.2 fun p hp =>
    ne_zero_of_alg_hom_complex_lem_3 cl aux_sym_8265 hC hk (Finset.mem_offDiag.1 hp).2.2, fun a φ hQ hφ x hx x' hx' e => ?_⟩
  by_contra aux_sym_8036
  rw [map_prod] at hQ
  refine Finset.prod_ne_zero_iff.1 hQ (x, x')
    (Finset.mem_offDiag.2 ⟨hfin.mem_toFinset.2 hx, hfin.mem_toFinset.2 hx', aux_sym_8036⟩) ?_
  have e' : φ = auxDef_3831 C k + ∑ j, a j • auxDef_3831 C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, laurent_eq_of_subalgebra_lem, auxDef_3831, shift] using hφ)
  simp only [e', map_add, map_sum, map_smul, smul_eq_mul] at e
  simp only [mvpoly_eval_eq_of_alg_hom_lem, mul_comm _ (a _), mul_sub, Finset.sum_sub_distrib]
  linear_combination e

end aux_sym_5167.aux_sym_7962.AuxNs5282
