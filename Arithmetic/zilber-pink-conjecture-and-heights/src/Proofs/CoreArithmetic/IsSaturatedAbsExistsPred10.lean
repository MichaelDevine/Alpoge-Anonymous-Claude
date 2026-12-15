import Proofs.PolynomialRings.MixedShimuraBoundsArtinGaloisNs2926
import Proofs.ComplexAnalytic.IsSaturatedComplexAnalyticExists
import Proofs.CoreArithmetic.IsSaturatedMvpolyPolyExists

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.IsSaturated
open PureShimura MixedShimura Set
open CoreArithmeticNs192.PolynomialRingsNs1144 (core_arithmetic_subset_lem_24 core_arithmetic_eq_lem_4272 core_arithmetic_eq_lem_6090 core_arithmetic_le_lem_1262 core_arithmetic_exists_lem_490)

theorem IsAbsExistsPred10 (a : CoreArithmeticStruct268) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (l1 : IsFinrankIffPred4) (emb : IsComplexAnalyticExistsPred32) (h_step_hyp_23984 : MatrixLinearNs1186) (matrix_linear_mem_lem_714 : IsSubmoduleExistsPred64) (aut : MixedShimura.IsArtinGaloisExistsPred448) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (grp : IsMatrixLinearExistsPred648)
    (core_arithmetic_eq_lem_3772 : IsMatrixExistsPred140) (polynomial_rings_eq_lem_776 : IsWittSubspaceEqPred1246) (polynomial_rings_eq_lem_4332 : IsComplexAnalyticEqPred336) (mod : IsArtinGaloisIffPred40) (alg : IsMatrixLinearEqPred1630) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) : IsMatrixLinearEventuallyPred20 := fun n D μ₀ p Γ C a' h V v => by
  have c := PolynomialRingsNs8.artinGaloisDef_132 matrix_linear_mem_lem_714 aut p
  have n1 := a.G.f.val_fld_2810
  obtain ⟨Γ₀, a₀, n₁, n₀, k, du⟩ := core_arithmetic_exists_lem_414 a convex_measure_eq_lem_2560 poly_prop_of_coeff_lem_4 l1 emb h_step_hyp_23984 mvpolyPolyIdealDef_138 grp core_arithmetic_eq_lem_3772 polynomial_rings_eq_lem_776 mod alg core_arithmetic_eq_lem_23704 p
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a' a₀
  have c₁ := AbelianHeightsNs16.SchemesCurvesNs32 aut mvpolyPolyIdealDef_138 p a₀ b (l.trans inf_le_right) nm
  have c₁' := AbelianHeightsNs16.SchemesCurvesNs32 aut mvpolyPolyIdealDef_138 p a' b (l.trans inf_le_left) nm
  have c₀ := AbelianHeightsNs16.SchemesCurvesNs32 (D := D.IsWittSubspaceLePred2) aut mvpolyPolyIdealDef_138 p a₀ b (l.trans inf_le_right) nm
  have h_step_hyp_55408 := AbelianHeightsNs16.SchemesCurvesNs32 (D := D.IsWittSubspaceLePred2) aut mvpolyPolyIdealDef_138 p a' b (l.trans inf_le_left) nm
  have o₁ := c₁.polynomial_rings_prop_lem_686 n₁.wf n₁.bdd
  have h_eq_hyp_7248 := c₀.polynomial_rings_prop_lem_686 n₀.wf n₀.bdd
  have st := c.artin_galois_prop_of_prime_lem_46 a'
  have wittSubspaceDef_596 : V ⊆ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := core_arithmetic_subset_lem_24 (𝓕 := MixedShimura.forms D μ₀ Γ) v
  obtain ⟨v0, v1⟩ := (st V).1 v
  obtain ⟨⟨δ, h1⟩, h2⟩ := h V v0
  have op : ∀ W, OptimalWithin D μ₀ Γ V W → OptimalWithin D.IsWittSubspaceLePred2 μ₀ Γ V W := fun W o => complex_analytic_prop_lem_18 (X := MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (𝓕 := MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ)
    (𝓖 := MixedShimura.forms D μ₀ Γ) (IsMultiplicativeSpectrumPoint := MixedShimura.WittSubspaceNs904 D.IsWittSubspaceLePred2 μ₀ Γ) (MatrixLinearNs1734 := MixedShimura.WittSubspaceNs904 D μ₀ Γ) (c := k) (fun W w => ((st W).1 w).1)
    (fun _ => matrix_linear_eq_lem_9180 c a') (fun W w => by
      obtain ⟨Y, y, rfl⟩ := core_arithmetic_exists_lem_490 c₁'.cl n1 o₁ c₁'.act c₁'.polynomial_rings_eq_lem_4466 w
      have sumDef_200 := matrix_linear_eq_lem_9180 c b y
      exact ⟨(core_arithmetic_eq_lem_4272 h_step_hyp_55408.cl n1 h_eq_hyp_7248 h_step_hyp_55408.act h_step_hyp_55408.polynomial_rings_eq_lem_4466 sumDef_200).trans ((core_arithmetic_eq_lem_4272 c₀.cl n1 h_eq_hyp_7248 c₀.act c₀.polynomial_rings_eq_lem_4466 sumDef_200).symm.trans
        ((du _ (c₁.core_arithmetic_prop_lem_12 y).1 (c₀.core_arithmetic_prop_lem_12 sumDef_200)).trans (congrArg (· + k) ((core_arithmetic_eq_lem_4272 c₁.cl n1 o₁ c₁.act c₁.polynomial_rings_eq_lem_4466 y).trans
          (core_arithmetic_eq_lem_4272 c₁'.cl n1 o₁ c₁'.act c₁'.polynomial_rings_eq_lem_4466 y).symm)))), h_eq_hyp_7248.bdd.mono ((core_arithmetic_eq_lem_6090 h_step_hyp_55408.cl n1 h_eq_hyp_7248 h_step_hyp_55408.act h_step_hyp_55408.polynomial_rings_eq_lem_4466
            (CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_eq_lem_5028 h_step_hyp_55408.act (core_arithmetic_subset_lem_24 y.1)).subset).subset.trans (core_arithmetic_le_lem_1262 (core_arithmetic_subset_lem_24 w.1)))⟩)
    ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, submoduleDef_184.ge (mem_connectedComponentIn p)⟩, by
      rw [submoduleDef_184, ((st (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2]⟩
    (fun S s => ⟨polynomial_rings_eq_of_mvpoly_poly_lem_1058 aut p s, polynomial_rings_eq_lem_4332 _ D μ₀ p Γ S a' s⟩)
    (fun S W s w l => w.2.1.elim fun μ m => complex_analytic_prop_lem_54 aut p a' s (AbelianHeightsNs16.matrix_eq_lem_84 ((st W).1 w.1).2) m (core_arithmetic_subset_lem_24 w.1 m) l) v o
  refine ⟨⟨δ, (complex_analytic_subset_lem_4 (D := D) (μ₀ := μ₀)).antisymm (complex_analytic_exists_lem_64 wittSubspaceDef_596 (AbelianHeightsNs16.matrix_eq_lem_84 v1) subset_rfl) ▸ complex_analytic_eq_lem_422 c h1⟩, fun δ t => ?_⟩
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := h2 δ (matrix_linear_le_of_tot_deg_lem t)
  refine ⟨f1.subset op, (Set.ncard_le_ncard op f1).trans f2, fun W o => ?_⟩
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := linear_recurrence_eq_lem_228 W (op W o)
  exact ⟨_, complex_analytic_eq_lem_422 c matrix_linear_mem_lem_1776, ⟨o.1, complex_analytic_exists_lem_64 (o.2.1.trans wittSubspaceDef_596) (AbelianHeightsNs16.matrix_eq_lem_84 ((st W).1 o.1.1).2) matrix_linear_ne_zero_lem_38.1.2⟩,
    fun Y y l => matrix_linear_ne_zero_lem_38.2 ⟨matrix_linear_eq_lem_9180 c a' y.1, y.2.trans complex_analytic_subset_lem_4⟩ l⟩

end MixedShimuraBounds.IsSaturated
