import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.ArtinGalois.ArtinGaloisNs308ProdMemMatrix

set_option autoImplicit false
namespace UniformPoints2.ArtinGaloisNs308
open MvPolynomial IntermediateField
theorem top : UniformPoints2.IsMatrixLinearEqPred862 := fun ⟨D, cont_deriv_norm_eq_lem_4, matrix_linear_eq_lem_14106⟩ ⟨c, cc, core⟩ => by
  refine ⟨fun σ => c (4 * σ + D σ), cc.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (.const 4) .id) cont_deriv_norm_eq_lem_4), fun k _ _ _ σ N l t ht F hF X cut dom => ?_⟩
  obtain ⟨α, a⟩ := artin_galois_le_of_submodule_sum_lem F hF
  obtain ⟨K, L, _, _, _, _, j, ξ, κ, r, primeDef_224, m, lm, η, f, artin_galois_eq_lem_276, s, g⟩ := (matrix_linear_eq_lem_14106 σ).2 k N l X α cut dom
  have nz : ∀ P, aeval ξ P ≠ 0 → ∃ x ∈ X, eval x P ≠ 0 := fun P o => by_contra fun u => o ((g P).2 fun x m => not_not.1 fun w => u ⟨x, m, w⟩)
  obtain o | o := (UniformBounds.GeneralPosition.points_2 (F : Set k) X).eq_empty_or_nonempty
  · exact ⟨1, totalDegree_one.trans_le (Nat.zero_le _), nz 1 (by simp), fun x m => (o.le m).elim⟩
  obtain ⟨x, IsMatrixLinearLePred76, hx⟩ := coeff_eq_lem_8 o (b := N + 2) (by simp) (by omega)
  obtain ⟨e, he⟩ := sum_prod_eq_of_mvpoly_poly_lem κ x fun i j => Submodule.span_mono s (a _ ((IsMatrixLinearLePred76 i).2 j))
  have tensor_liouville_eq_lem : ∀ i, IsConvexMeasureExistsPred2 N κ (algebraMap (adjoin ℚ t) k ∘ e) i = x i := fun i => funext (he i)
  obtain ⟨n, ln, P, p, d, z⟩ := core (4 * σ + D σ) k K L j m _ N σ r κ ξ η f trivial (by omega) artin_galois_eq_lem_276 (adjoin ℚ t) (algebraMap _ k) e
    (fun S => (matrix_linear_nonempty_lem_12 (algebraMap (adjoin ℚ t) k) ht Subtype.prop S).map fun f => f.toRingHom.toRatAlgHom) fun i P p => by
      rw [tensor_liouville_eq_lem]
      exact (g P).1 p _ (IsMatrixLinearLePred76 i).1
  exact ⟨P, d.trans ln, nz P p, (hx n P d).1 (Set.forall_mem_image.2 fun i w => tensor_liouville_eq_lem i ▸ z i w)⟩
end UniformPoints2.ArtinGaloisNs308
