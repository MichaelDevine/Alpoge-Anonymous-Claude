import Proofs.PolynomialRings.HComplexAnalytic104
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearMem
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002
import Proofs.ComplexAnalytic.LComplexAnalyticExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.MatrixLinearNs304
open Matrix PureShimura.L

theorem matrix_linear_eq_zero_lem_1492 {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : D.ArtinGaloisNs1668 U y) :
    ∀ w ∈ U, (∀ x ∈ U, w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0) → w = 0 := fun _ a k => funext fun j => Rat.cast_eq_zero.1
  (congrFun (complex_analytic_eq_zero_lem_56 h _ (submodule_iff_lem_144 a) (complex_analytic_eq_zero_lem_58 k)) j)

theorem matrix_linear_le_lem_378 : IsPolynomialRingsEqPred312 := by
  intro _ val_lt_lem_128 mkPlacedTensor S D σ y u U N v m a p
  obtain ⟨u', w, -⟩ := (MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 (S.C D)) σ y y u m).1
  have M := matrix_linear_eq_lem_13516 a.1.1
  have l : D.submoduleDef_14 y ≤ U := sInf_le ⟨a.1.2.1, a.1.2.2⟩
  have e : U = D.submoduleDef_14 y ⊔ U ⊓ D.cen (D.submoduleDef_14 y) := le_antisymm (fun z h => by
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := complex_analytic_exists_of_submodule_lem _ (matrix_linear_eq_zero_lem_1492 (abelian_heights_eq_lem_404 M)) z
    have c := sub_mem h (l mvpoly_poly_eq_lem_1986)
    exact Submodule.mem_sup.2 ⟨b, mvpoly_poly_eq_lem_1986, z - b, ⟨c, matrix_linear_iff_lem_1120.2 fun x k => matrix_linear_eq_zero_lem_1492 (abelian_heights_eq_lem_404 M) _ (a.2 x (l k) _ c) fun t r => by
      rw [matrix_eq_lem_1636, polynomial_rings_eq_lem_4406 _ (M.2.1 x k t r), neg_zero]⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  obtain ⟨v', p', r⟩ := ((MatrixLinearNs806.k D u u' w U U ((congrArg₂ (CombinatoricsGraphNs26 u) e e).mpr ((MatrixLinearNs806.k D u u' w _ _
    (val_lt_lem_128 S D σ y y u m).2.1).2.1 (U ⊓ D.cen (D.submoduleDef_14 y)) (U ⊓ D.cen (D.submoduleDef_14 y)) fun N q a h => ⟨a, h, fun i => mkPlacedTensor D _ σ y u m a
      (matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 h.2) y M.2.2) N i q⟩).2)).2.2.2.2 le_rfl).2 N v N p ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  rwa [show v' = v from ext_iff_mulVec.2 fun z => MatrixLinearNs806.matrix_inj_eq_lem_4 (sub_eq_zero.1 (matrix_linear_eq_zero_lem_1492 (abelian_heights_eq_lem_404 a.1) _
    (sub_mem (p'.2 z).1 (p.2 z).1) fun x k => by
      rw [← sub_sub_sub_cancel_left _ _ ((N : ℚ) • submoduleDef_248 z), sub_dotProduct, (p.2 z).2 x k, (p'.2 z).2 x k, sub_zero]))] at r

end PureShimura.H.MatrixLinearNs304
