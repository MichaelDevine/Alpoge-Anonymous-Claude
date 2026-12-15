import Proofs.ConvexMeasure.CoreArithmeticNs3214Size
import Proofs.PolynomialRings.PolynomialRingsNs2328MatrixLinearEq
set_option autoImplicit false

namespace SmoothHypersurfaces.CoreArithmeticNs3214
open MvPolynomial

theorem polynomial_rings_eq_lem_2206 : CoreArithmeticNs134 → CoreArithmeticNs498 → IsDerivExistsPred18 → Closed2 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 polynomialRingsDef_124 val_exists_lem_54 n S _ _ M d F ξ hd hF hξ mvpoly_poly_eq_lem_1152
  have L := witt_subspace_eq_of_mvpoly_poly_lem_350 n S M
  have cp : ∀ i j, Commute ((2 : ℂ) • M.c (.inr i)) (M.p' j) := fun i j =>
    (((show Commute (M.c (.inr i)) (M.c' (.inl j)) from sub_eq_zero.1 ((M.alg.prop_fld_104 _ _).trans (by simp))).sub_right (M.alg.comm _ _)).smul_right _).smul_left _
  obtain ⟨ρ, hρ⟩ := polynomialRingsDef_124 (Fin n ⊕ Fin n) (Module.End ℂ S) (Sum.elim (fun i => (2 : ℂ) • M.c (.inr i)) M.p') (by
    rintro (i | i) (j | j)
    exacts [((M.alg.comm _ _).smul_right _).smul_left _, cp i j, (cp j i).symm, (L.pp i j).2.2])
  have hp : ∀ j, ρ (X (.inr j)) = M.p' j := fun j => hρ _
  obtain ⟨q, hq, hw⟩ := val_exists_lem_54 n S M d F ξ (ρ.comp (rename .inl)) hd (fun i => by rw [AlgHom.comp_apply, rename_X]; exact hρ _) hF hξ mvpoly_poly_eq_lem_1152
  have em : M.m = ρ.comp (aeval fun i => X (.inl i) + (2 : ℂ) • X (.inr i)) := algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, map_add, map_smul, hρ, hp, M.prop_fld_1412, ArtinGaloisNs80.p', Sum.elim_inl]
    module
  choose Φ hΦ using PolynomialRingsNs2328.abelian_heights_lt_lem_46 (ι := Fin n)
  have e : ∀ g, ρ (rename .inl g + ∑ j, X (.inr j) * Φ g j) = M.m g := fun g => by rw [em, AlgHom.comp_apply, hΦ]
  have ce : ∀ s r, Commute (M.e s) (ρ r) ∧ Commute (M.e' s) (ρ r) := fun s r =>
    ⟨PolynomialRingsNs2328.core_arithmetic_exists_lem_318 ρ (by rintro (i | i) <;> rw [hρ]; exacts [(M.mvpoly_poly_eq_lem_1066 s _).1.smul_right _, (L.tensor_liouville_eq_lem s i).2.1]) r,
      PolynomialRingsNs2328.core_arithmetic_exists_lem_318 ρ (by rintro (i | i) <;> rw [hρ]; exacts [(M.mvpoly_poly_eq_lem_1066 s _).2.2.1.smul_right _, (L.tensor_liouville_eq_lem s i).2.2.2]) r⟩
  obtain ⟨u, h1, h2⟩ := PolynomialRingsNs2328.matrix_linear_prop_of_matrix_lem (ρ : MvPolynomial (Fin n ⊕ Fin n) ℂ →+* Module.End ℂ S) (fun i => M.e (.inl i)) (fun i => M.e (.inr i)) (fun i => M.e' (.inr i))
    (fun i r => (ce _ r).1) (fun i r => (ce _ r).1) (fun i r => (ce _ r).2) (fun i j => M.matrix_linear_le_lem_378.anti _ _) (fun i j => M.matrix_linear_le_lem_378.anti _ _)
    (fun i j => (M.matrix_linear_le_lem_378.matrix_linear_le_lem_378 _ _).trans (by simp)) (fun i j => (M.matrix_linear_le_lem_378.matrix_linear_le_lem_378 _ _).trans (by simp)) (fun j => X (.inr j)) (fun i => rename .inl (pderiv i F))
    (fun i => Φ (pderiv i F)) (rename .inl ξ + ∑ j, X (.inr j) * Φ ξ j) M.l M.prop_fld_1698 q hq
  simp only [RingHom.coe_coe, e, hp] at h1 h2
  refine ⟨u, h1, h2.trans ?_⟩
  have lp : ∀ j v, M.l (M.p' j v) = 0 := fun j v => by
    rw [ArtinGaloisNs80.p', LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, M.prop_fld_1312, sub_self, smul_zero]
  rw [AlgHom.comp_apply] at hw
  rw [← e, map_add, LinearMap.add_apply, hw, map_add, M.prop_fld_1026, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_eq_zero fun j _ => ?_, add_zero]
  rw [map_mul, hp, Module.End.mul_apply, lp]
end SmoothHypersurfaces.CoreArithmeticNs3214
