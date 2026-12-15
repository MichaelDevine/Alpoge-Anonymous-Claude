import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.PolynomialRings.JPolynomialRingsEqPart2

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L CoreArithmeticNs3622 MatrixLinearNs2372.F Module Matrix Metric Filter Topology MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ComplexAnalyticNs154 IsMvpolyPolyMatrixExistsPred142 ArtinGaloisNs1088)
open OptimalSubvarieties (subsetEqualIndicator)
open OptimalSubvarieties.N (analytic_exists_lem_6 analytic_eventually_lem_2 analytic_iff_lem submoduleSubmoduleDef matrix_linear_prop_lem_2336 abelian_heights_eventually_lem_10 artin_galois_iff_lem_696 artin_galois_subset_lem_16)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}
set_option maxHeartbeats 800000 in
theorem _root_.WittSubspaceNs918.polynomial_rings_eq_lem_4232 {inf_place_fld_8 : ℕ} (lb : WittSubspaceNs918.MatrixLinearNs380 inf_place_fld_8) (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) (mvpolyPolyDef_182 : WittSubspaceNs918.IsArtinGaloisIffPred40 inf_place_fld_8) (as : WittSubspaceNs918.IsArtinGaloisExistsPred542 inf_place_fld_8) (al : WittSubspaceNs918.IsMatrixLinearEqPred1630 inf_place_fld_8) : WittSubspaceNs918.IsWittSubspaceMemPred10 inf_place_fld_8 := fun g =>
    ArtinGaloisNs298.PolynomialRingsNs256.mono (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (lb.good g) (al g)) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (as g) (mvpolyPolyDef_182 g)))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, al⟩, as, mvpolyPolyDef_182⟩ r 𝔲 D h3 B κ _ θ h_step_hyp_59978 hb V Z x₁ hV hx hO IsConvexMeasureExistsPred82 hr => by
  obtain ⟨c₀, hc⟩ := ((a.b.val_fld_5832 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.matrix_linear_ne_zero_of_matrix_lem_2 hO.1)
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (hb.model.ne _ (hx.2.2.1 0 (mem_ball_self one_pos)))
  obtain ⟨⟨_, m⟩, -⟩ := mvpolyPolyDef_182 r 𝔲 D h3 B κ θ h_step_hyp_59978 hb
  replace al := al r 𝔲 D h3 B κ θ h_step_hyp_59978 hb
  have c1 := OptimalSubvarieties.N.artin_galois_eq_lem_3802 a.b hx.1 M
  obtain ⟨x, hT, e0, h1, h_eq_hyp_9622, h4⟩ := polynomial_rings_exists_lem_758 x₀ core_arithmetic_le_lem_1308 hx (P := fun p => ((OptimalSubvarieties.co M p.1 (none, c₀) ≠ 0 ∧ OptimalSubvarieties.prod_eq_lem_2 D.α (OptimalSubvarieties.co M p.1) i₀ ≠ 0) ∧
    θ p.2 j₀ ≠ 0) ∧ (∀ i, OptimalSubvarieties.prod_eq_lem_2 Z.β (OptimalSubvarieties.co M p.1) i ≠ 0 ∧ OptimalSubvarieties.prod_eq_lem_2 Z.β' (OptimalSubvarieties.co M p.1) i ≠ 0) ∧ p ∈ V ∧ p.1 ∈ Z.Z)
    ((((abelian_heights_eventually_lem_10 c1 hc).and (abelian_heights_eventually_lem_10 (artin_galois_iff_lem_696 c1 D.α) hi)).and (abelian_heights_eventually_lem_10 (polynomial_rings_eq_lem_5254 hx hb) hj)).and
      ((eventually_all.2 fun i => (abelian_heights_eventually_lem_10 (artin_galois_iff_lem_696 c1 Z.β) (hO.2 i).1).and (abelian_heights_eventually_lem_10 (artin_galois_iff_lem_696 c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) IsConvexMeasureExistsPred82)))
  have n0 : ∀ t ∈ ball (0 : ℂ) 1, artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (x t) ((none, c₀), j₀) ≠ 0 ∧ artin_galois_exists_lem_240 D.θ θ (x t) (i₀, j₀) ≠ 0 := fun t h =>
    ⟨mul_ne_zero (h1 t h).1.1.1 (h1 t h).1.2, mul_ne_zero (h1 t h).1.1.2 (h1 t h).1.2⟩
  obtain ⟨l, a1, a2, a3⟩ := as h3 r B κ θ h_step_hyp_59978 hb x _ hT fun t h => (n0 t h).1
  rw [e0] at hr ⊢
  have c2 := OptimalSubvarieties.N.artin_galois_eq_lem_3802 a.b hT.1 M
  have matrix_linear_eq_lem_12938 : ComplexAnalyticNs154 fun t => artin_galois_exists_lem_240 D.θ θ (x t) := fun i => (artin_galois_iff_lem_696 c2 D.α i.1).fun_mul (polynomial_rings_eq_lem_5254 hT hb i.2)
  replace c2 : ComplexAnalyticNs154 fun t => artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (x t) := fun i => (c2 i.1).fun_mul (polynomial_rings_eq_lem_5254 hT hb i.2)
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ := OptimalSubvarieties.N.polynomial_rings_exists_lem_756 a.G m matrix_linear_eq_lem_12938 fun t h => ⟨matrix_linear_mem_lem_678 hT t h, (n0 t h).2⟩
  have combinatoricsGraphDef_634 : ComplexAnalyticNs154 fun t => linear_recurrence_le_lem (artin_galois_exists_lem_240 D.θ θ) (i₀, j₀) (x t) := fun i => (matrix_linear_eq_lem_12938 i).fun_div (matrix_linear_eq_lem_12938 _) fun t h => (n0 t h).2
  have combinatoricsGraphDef_290 : ComplexAnalyticNs154 fun t => linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) ((none, c₀), j₀) (x t) := fun i => (c2 i).fun_div (c2 _) fun t h => (n0 t h).1
  have h_le_hyp_11112 := (a.G.f.val_fld_4174 _ _ _ _ _ combinatoricsGraphDef_634 combinatoricsGraphDef_290 complexAnalyticDef_66).2 fun j => OptimalSubvarieties.N.mvpoly_poly_exists_lem_68 a.k combinatoricsGraphDef_634 (f := fun t => linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) ((none, c₀), j₀) (x t) j)
    (fun _ => combinatoricsGraphDef_290 j) fun t ht => OptimalSubvarieties.N.artin_galois_eq_lem_3316 (x := artin_galois_exists_lem_240 D.θ θ (x t)) (n0 t ht).2 (polynomial_rings_eq_lem_7390 (h1 t ht).1.1.2 (h1 t ht).1.2
      (((a.b.val_fld_2866 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.1.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2) _ j)
  have polynomial_rings_le_lem_1056 := a3 _ _ (polynomial_rings_eq_lem_2892 a sqrtNormIntegralDef hT a1 a2) h_le_hyp_11112
  have polynomial_rings_le_lem_1128 := a3 _ _ (h_eq_hyp_9622 _ (hr l a1 (h4 _ _ a1 a2))) h_le_hyp_11112
  have L := (l1 g r B).2
  have nm := fun p h => ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1
  have core_arithmetic_eq_lem_10620 := fun p h => (al _ p (nm p h) le_sup_right).2
  have m0 := artin_galois_subset_lem_16 abelianHeightsDef_260.1 complexAnalyticDef_38
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := finrank_matrix_eq_lem_8 a D.symm a1
  obtain ⟨convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := finrank_matrix_eq_lem_8 a D.symm (matrix_linear_eq_lem_10312 a a1 (nm _ m0)).1
  have polynomial_rings_le_lem_1756 := polynomial_rings_le_lem_1016 l1 convexMeasureDef_106 (matrix_linear_eq_lem_10312 a n1 (nm _ m0)).1 (polynomial_rings_subset_lem_54 ⟨le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right), le_rfl⟩)
  have polynomial_rings_le_lem_1080 := OptimalSubvarieties.finrank_submodule_le_lem_6 (inf_le_inf_left (subsetEqualIndicator g 𝔲) (inf_le_left (a := l) (b := tensorLiouvilleDef_70 𝔲 (x 0))).1) (x 0).1
  refine ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128 V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => ?_⟩
  obtain ⟨γ, u, δ, v, z, w, e⟩ := complexAnalyticDef_128 _ (al _ _ n1 le_sup_left).1.1 (fun t h => artin_galois_mem_lem_1248 (polynomial_rings_subset_lem_54 (l := l) (k := (subsetEqualIndicator g 𝔲 ⊔ l.1, l.2)) ⟨le_sup_right, le_rfl⟩ (a2 t h))) hτ
  have val_fld_6070 := ((((L _ _).2 n1).2.2.1 z w).2.2.2 𝔲 le_sup_left)
  have h_ne_zero_hyp_1104 := (artin_galois_mem_lem_78 poly_exists_lem_24 l1 D.symm (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u) (core_arithmetic_le_lem_6248 x₀.lv _ h3 v) (((L _ _).2 n1).2.1 w)).2.2
  have h_le_hyp_3226 := core_arithmetic_eq_lem_10620 τ (artin_galois_subset_lem_16 abelianHeightsDef_260.1 hτ)
  have h_le_hyp_20 := core_arithmetic_eq_lem_10620 _ m0
  rw [← show τ = matrix_linear_eq_lem_120 γ δ z from e] at h_ne_zero_hyp_1104
  simp only [coreArithmeticDef_62]
  omega
end MixedShimura.J
end
