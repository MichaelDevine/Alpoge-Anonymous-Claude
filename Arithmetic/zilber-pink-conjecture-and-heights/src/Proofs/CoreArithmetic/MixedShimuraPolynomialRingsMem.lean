import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.MatrixLinear.MixedShimuraMatrixLinearExists

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L MixedShimura.L CoreArithmeticNs3622 MatrixLinearNs2372.F Module Matrix Metric Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}
theorem _root_.WittSubspaceNs918.polynomial_rings_mem_lem_68 {inf_place_fld_8 : ℕ} (lb : WittSubspaceNs918.MatrixLinearNs380 inf_place_fld_8) (a : CoreArithmeticStruct268) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (core_arithmetic_eq_lem_23704 : WittSubspaceNs918.IsWittSubspaceIffPred12 inf_place_fld_8) (al : WittSubspaceNs918.IsMatrixLinearEqPred1630 inf_place_fld_8) : WittSubspaceNs918.IsWittSubspaceDvdPred inf_place_fld_8 fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, ArtinGaloisNs1668 l x →
    Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) ∧ dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) (abelian_heights_le_lem_94 M (submoduleAbsDef l x)) = finrankDef_12 l x := fun g =>
  ArtinGaloisNs298.PolynomialRingsNs256.mono (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_23704 g) (al g)) (lb.matrix_linear_eq_zero_lem_420 g)) fun M _ ⟨⟨core_arithmetic_eq_lem_23704, al⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b l x n => by
    obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
    have e : Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) = Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) := funext fun W => propext
      ((((core_arithmetic_eq_lem_23704 r _ 𝒟 h3 B κ θ 𝒯 b).2.1 ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => by
        have hp := OptimalSubvarieties.N.artin_galois_subset_lem_16 c u
        obtain ⟨v1, v2⟩ := (abs_exists_lem_138 a convex_measure_eq_lem_2560 𝒟.symm hp).1 v
        obtain ⟨S, s1, s2⟩ := (((a.l.val_fld_3830 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
        have : S = 0 := by simpa [OptimalSubvarieties.submoduleMatrixSubmoduleDef] using s1
        rwa [show z = p from Prod.ext (by rw [s2, this]; simp [OptimalSubvarieties.IsMatrixCoeffMatrixEqZeroPred]) v2]))
    have e1 : Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) = Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) := by unfold MatrixLinearNs2372.F.Subvariety; rw [e]
    have e2 : dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) = dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) := by unfold MatrixLinearNs2372.F.dim MatrixLinearNs2372.F.chains_2; rw [e1]
    simpa only [e1, e2, finrank_bot, add_zero] using al r _ 𝒟 h3 B κ θ 𝒯 b l x n (submodule_le_lem_46 a _)
end MixedShimura
end
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L MixedShimura.L CoreArithmeticNs3622 MatrixLinearNs2372.F Module Matrix Metric Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}
theorem _root_.WittSubspaceNs918.matrix_linear_eq_lem_4748 {inf_place_fld_8 : ℕ} (lb : WittSubspaceNs918.MatrixLinearNs380 inf_place_fld_8) (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (core_arithmetic_le_lem_2090 : IsComplexAnalyticIffPred4) (core_arithmetic_eq_lem_23704 : WittSubspaceNs918.IsWittSubspaceIffPred12 inf_place_fld_8) (mvpolyPolyDef_182 : WittSubspaceNs918.IsArtinGaloisIffPred40 inf_place_fld_8) (al : WittSubspaceNs918.IsMatrixLinearEqPred1630 inf_place_fld_8) : WittSubspaceNs918.IsAbsMemPred60 inf_place_fld_8 := by
  intro g
  refine ArtinGaloisNs298.PolynomialRingsNs256.mono (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_23704 g) (al g)) (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (mvpolyPolyDef_182 g) (WittSubspaceNs918.polynomial_rings_mem_lem_68 lb a convex_measure_eq_lem_2560 core_arithmetic_eq_lem_23704 al g)))
    (ArtinGaloisNs298.PolynomialRingsNs256.core_arithmetic_eq_lem_264 (lb.good g) (lb.as g))) ?_
  rintro M M0 ⟨⟨⟨core_arithmetic_eq_lem_23704, al⟩, mvpolyPolyDef_182, a0⟩, ⟨c, h_step_hyp_59978, hg⟩, as⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV ⟨_, y⟩ polynomial_rings_eq_lem_934 IsAbsExistsPred342 T₁ hT₁ rfl h1 h2 t₀ t1
  obtain ⟨⟨h_step_hyp_48706, m₀⟩, core_arithmetic_eq_lem_23704, -⟩ := core_arithmetic_eq_lem_23704 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have sep := (mvpolyPolyDef_182 r 𝔲 𝒟 h3 B κ θ 𝒯 b).2
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine by_contra fun t2 => IsAbsExistsPred342 ?_
  have hp := OptimalSubvarieties.N.artin_galois_subset_lem_16 hV polynomial_rings_eq_lem_934
  obtain ⟨c₀, hc⟩ := ((a.b.val_fld_5832 g r M c h_step_hyp_59978 hg).off _ hp.1).2 none
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (b.model.ne _ hp.2)
  replace hj : θ y j₀ ≠ 0 := hj
  obtain ⟨T, hT, e0, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := OptimalSubvarieties.N.polynomial_rings_exists_lem_758 a.l hT₁ (P := fun Z => OptimalSubvarieties.co M Z (none, c₀) ≠ 0 ∧ (Z, y) ∈ V)
    ((OptimalSubvarieties.N.abelian_heights_eventually_lem_10 (OptimalSubvarieties.N.artin_galois_eq_lem_3802 a.b hT₁ M) hc).and (eventually_of_mem (ball_mem_nhds _ one_pos) h1))
    ⟨t₀, t1, fun e => t2 (by rw [e]; exact OptimalSubvarieties.matrix_linear_mem_lem_1500 _ hp.1)⟩
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT r2 fun t h => (r1 t h).1
  obtain ⟨W, abelianHeightsDef_260, -, complexAnalyticDef_128, complexAnalyticDef_66⟩ := OptimalSubvarieties.N.polynomial_rings_exists_lem_756 a.G m₀ (T := fun t => ((T t, y) : B.P r))
    (fun i => (OptimalSubvarieties.N.artin_galois_eq_lem_3802 a.b hT M i.1).mul_const (θ y i.2)) (i₀ := ((none, c₀), j₀))
    fun t h => ⟨⟨hT.2 t h, hp.2⟩, mul_ne_zero (r1 t h).1 hj⟩
  have polynomial_rings_le_lem_1128 := a3 1 _ (matrix_linear_le_lem_238 _ h2) fun j => (complexAnalyticDef_66 fun i => (j i, j₀)).imp fun P u => ⟨u.1, fun t ht => by
    simpa only [linear_recurrence_le_lem, artin_galois_exists_lem_240, mul_div_mul_right _ _ hj] using u.2 t ht⟩
  rw [← e0] at a1 a2 polynomial_rings_le_lem_1128
  have wittSubspaceDef_592 : B.E.ArtinGaloisNs1668 (matrixLinearDef_962 (B.e ∘ .inr) ⊥) (B.IsMatrixLinearLePred (T₁ 0, y)) := (matrix_linear_eq_lem_1284 B.card_prod_le_lem_40).matrix_linear_prop_lem_2132 (matrix_linear_mem_lem_328 hp) (by rw [ArtinGaloisStruct264]; exact submodule_eq_zero_lem_40 hp.2)
  have n : ArtinGaloisNs1668 (B := B) (𝔩, matrixLinearDef_962 (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨a1, wittSubspaceDef_592⟩
  have polynomial_rings_le_lem_1056 := (core_arithmetic_le_lem_2090 g r B _ _ ⊥ n fun v => Iff.of_eq (congrArg (· ∈ (⊥ : MatrixLinearNs1520 B.D.n)) (funext fun i => (matrix_linear_exists_lem_1056 i).symm))).2
  rw [finrank_eq_zero_lem_8] at polynomial_rings_le_lem_1056
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := a0 _ _ n
  have h_step_hyp_40694 : W = abelian_heights_le_lem_94 M (submoduleAbsDef (B := B) (𝔩, matrixLinearDef_962 (B.e ∘ .inr) ⊥) (T₁ 0, y)) := by_contra fun ne => by
    have := ((a.G.f.val_fld_2810 _ _ _ (a.G.f.val_fld_4112 _ _ _ _ _ m₀).1).2.2.2.2 W abelianHeightsDef_260).2 _ matrix_linear_mem_lem_1776
      ((complexAnalyticDef_128 _ matrix_linear_mem_lem_1776.1 fun t h => artin_galois_mem_lem_1248 ((matrix_linear_iff_lem_592 hp).2 ⟨a2 t h, rfl⟩)).ssubset_of_ne ne)
    dsimp only at polynomial_rings_le_lem_1056
    omega
  have h_mem_hyp_996 := h_step_hyp_40694.ge.trans (complexAnalyticDef_128 V (((core_arithmetic_eq_lem_23704 ⊤).1 V).1 hV).1 fun t h => (r1 t h).2)
  obtain ⟨s1, s2⟩ := matrix_linear_exists_lem_360 a 𝒟.symm a1
  have n' : ArtinGaloisNs1668 (B := B) (OptimalSubvarieties.subsetEqualIndicator g 𝔲 ⊔ 𝔩, matrixLinearDef_962 (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨s1, wittSubspaceDef_592⟩
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := al _ _ n' le_sup_left
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := ((l1 g r B).2 _ _).2 n'
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, -⟩ := (l1 g r B).1 𝔲 𝒟.symm _ hp
  have nm := fun x hx => (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 𝒟.symm x hx).1).1
  refine ⟨_, witt_subspace_eq_lem_336, artin_galois_mem_lem_1248 linear_recurrence_eq_lem_486, fun z hz => ?_, not_lt.1 fun lt => t2 (matrix_linear_le_lem_1950 _ _ core_arithmetic_eq_lem_20322.1 (fun t h => ?_) t₀ t1), fun z hz => ?_⟩
  · have val_fld_6270 := OptimalSubvarieties.N.artin_galois_subset_lem_16 witt_subspace_eq_lem_336.1 hz
    obtain ⟨γ, i, δ, d, z₁, v, e⟩ := hz
    obtain ⟨v1, v2⟩ := (matrix_linear_iff_lem_592 hp).1 v
    obtain ⟨Z, v3, matrix_linear_le_lem_1238⟩ := s2 _ v1
    have IsConvexMeasureExistsPred82 : (Z, y) ∈ B.X r := ⟨v3.1, hp.2⟩
    exact OptimalSubvarieties.N.witt_subspace_mem_lem_272 hV (h_mem_hyp_996 (artin_galois_mem_lem_1248 ((matrix_linear_iff_lem_592 (z := (Z, y)) hp).2 ⟨v3, rfl⟩))) val_fld_6270
      ((sep _ IsConvexMeasureExistsPred82 z val_fld_6270).2 ⟨γ, i, δ, d, z₁, (abs_exists_lem_138 a convex_measure_eq_lem_2560 𝒟.symm IsConvexMeasureExistsPred82).2 ⟨matrix_linear_le_lem_1238, v2⟩, e⟩)
  · refine ((linear_recurrence_eq_lem_844 _ core_arithmetic_eq_lem_20322).2.2.2.2 ?_ ((matrix_linear_iff_lem_592 (z := (T t, y)) hp).2 ⟨OptimalSubvarieties.submodule_exists_lem_20 le_sup_right _ (a2 t h), rfl⟩)).1
    rw [inf_eq_right.2 (show ((OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_sup_left, bot_le⟩), wittMvpolyPolyDef_84]
    omega
  · obtain ⟨γ, i, δ, d, z₁, v, rfl⟩ := hz
    obtain ⟨m1, -, log_sum_prod_exists_lem⟩ := artin_galois_mem_lem_78 poly_exists_lem_24 l1 𝒟.symm (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l i) (core_arithmetic_le_lem_6248 x₀.lv _ h3 d) (linear_recurrence_eq_lem_500 v)
    have core_arithmetic_le_lem_1694 := (al _ _ (nm _ m1) le_sup_right).2
    have y2 := (al _ _ (nm _ hp) le_sup_right).2
    have h_val_hyp_172 := (linear_recurrence_eq_lem_320 z₁ v).2.2.2 𝔲 le_sup_left
    have IsWittSubspaceLtPred50 := (((((l1 g r B).2 _ _).2 (linear_recurrence_eq_lem_844 _ (nm _ hp)).1).2.2.2 _ core_arithmetic_eq_lem_20322).2.2.1)
    rw [inf_eq_right.2 (show ((OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_inf le_sup_left le_sup_right, bot_le⟩), wittMvpolyPolyDef_84] at IsWittSubspaceLtPred50
    exact (by omega : ∀ s s' w u m m' m₁ k k', s + u = m → s' + u = m' → m = m₁ → m₁ + k ≤ m' + k' → u ≤ k → w + u = k' → s ≤ s' + w)
      _ _ _ _ _ _ _ _ _ core_arithmetic_le_lem_1694 y2 log_sum_prod_exists_lem h_val_hyp_172 IsWittSubspaceLtPred50 core_arithmetic_exists_lem_182
end MixedShimura
end
