import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs
import Proofs.MatrixLinear.ArtinGaloisNs1898MatrixLinearEq

set_option autoImplicit false
namespace SmoothHypersurfaces.EffectiveForm
open MvPolynomial

theorem polynomial_rings_eq_lem_4840 : IsMvpolyPolyInjExistsPred4 := by
  intro n d N A _
  refine ⟨fun y => ⟨ArtinGaloisNs1898.hom _, fun h k _ φ x _ hx => _root_.funext fun i => ArtinGaloisNs1898.mvpoly_poly_eq_lem_20 φ x (h i) hx, fun B _ φ => ?_⟩, fun F G hF hG => ?_⟩
  · have e1 : mvpolyPolySumDef_66 (φ ∘ y) = map φ (mvpolyPolySumDef_66 y) := by
      simp only [mvpolyPolySumDef_66, map_sum, map_mul, map_prod, map_C, map_X, Function.comp_apply]
    have e2 : ∀ i j, mvpolyPolySumDef_22 (φ ∘ y) i j = map φ (mvpolyPolySumDef_22 y i j) := fun i j => by
      simp only [mvpolyPolySumDef_22, map_sum, map_mul, map_prod, map_C, ArtinGaloisNs1898.opt, Function.comp_apply]
    have matrix_linear_eq_lem_9940 : ∀ i, (X i ^ N = ∑ j, mvpolyPolySumDef_22 (φ ∘ y) i j * pderiv j (mvpolyPolySumDef_66 (φ ∘ y))) ↔
        map φ (X i ^ N) = map φ (∑ j, mvpolyPolySumDef_22 y i j * pderiv j (mvpolyPolySumDef_66 y)) := fun i => by
      simp only [e1, e2, map_sum, map_mul, map_pow, map_X, pderiv_map]
    exact ⟨e1, fun h i => (matrix_linear_eq_lem_9940 i).2 (congrArg _ (h i)), fun hφ h i => map_injective φ hφ ((matrix_linear_eq_lem_9940 i).1 (h i))⟩
  · obtain ⟨a, ha⟩ := ArtinGaloisNs1898.sum_eq_lem_32 hF
    choose b hb using fun i j => ArtinGaloisNs1898.witt_subspace_eq_of_mvpoly_poly_lem (hG i j)
    exact ⟨Sum.elim a fun q => b q.1.1 q.1.2 q.2, ha, _root_.funext fun i => _root_.funext fun j => hb i j⟩

end SmoothHypersurfaces.EffectiveForm
