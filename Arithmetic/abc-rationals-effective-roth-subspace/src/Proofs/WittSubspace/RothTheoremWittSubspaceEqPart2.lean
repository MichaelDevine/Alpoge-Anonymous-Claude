import Proofs.CombinatoricsGraph.RothTheoremWittMvpolyPoly

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem witt_subspace_eq_lem_2300 : IsWittMvpolyPolyExistsPred30 := by
  intro p _ n d F hd hF hp hsq
  obtain ⟨α, β, hfac, hα, hαβ⟩ := witt_mvpoly_poly_ne_zero_lem p d F hd hF hp hsq
  refine ⟨α, β, fun j _ => ?_, fun i => Or.inl (hα i), hαβ⟩
  have key : wittIdealPrimeDef p n F = eval₂Hom
      (WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n))))
      (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p))
          (MvPolynomial.map (Int.castRingHom (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) F) := by
    rw [wittIdealPrimeDef, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have core_arithmetic_eq_lem_7230 : wittIdealPrimeDef p n F = ∏ i, wittWittPrimeDef p n (α i) (β i) := by
    rw [key, hfac, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [wittWittPrimeDef]
  rw [core_arithmetic_eq_lem_7230]

end ExplicitBounds.RothTheorem
