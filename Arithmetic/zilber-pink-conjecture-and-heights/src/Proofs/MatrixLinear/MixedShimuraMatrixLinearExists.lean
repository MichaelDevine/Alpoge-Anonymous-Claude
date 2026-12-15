import Proofs.MatrixLinear.MixedShimuraAbsExists138

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L MixedShimura.L CoreArithmeticNs3622 MatrixLinearNs2372.F Module Matrix Metric Filter Topology
open OptimalSubvarieties (ConvexMeasureNs412.mono ConvexMeasureNs412.core_arithmetic_eq_lem_264)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}

open OptimalSubvarieties MatrixLinearNs2372 Complex in
theorem matrix_linear_exists_lem_360 (a : CoreArithmeticStruct268) (hu : MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) {𝔥 : MatrixLinearNs2372.Lie (g + r)} {T₀ : ArtinGaloisNs1088 (g + r)} (h : OptimalSubvarieties.ArtinGaloisNs1668 𝔥 T₀) : OptimalSubvarieties.ArtinGaloisNs1668 (subsetEqualIndicator g 𝔲 ⊔ 𝔥) T₀ ∧
    ∀ T ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲 ⊔ 𝔥) T₀, ∃ T' ∈ OptimalSubvarieties.submoduleAbsDef 𝔥 T₀, T ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T' := by
  have l := a.l
  obtain ⟨a1, -, a3, -⟩ := l.val_fld_388 g r
  have nm := artin_galois_le_lem_684 l 𝔲 h.2.1
  refine ⟨(((l.val_fld_546 g r _ _ (((l.val_fld_3830 g r).2.2 _ h.1).2.2.2.2.2 𝔲 hu).2.1).2.2.2.1 _ h).2.2.2.2 nm).1, fun T w => ?_⟩
  have hT := w.1
  obtain ⟨h_step_hyp_41076, e⟩ : ∃ h_step_hyp_41076 : MatrixLinearNs2372.Lie (g + r), h_step_hyp_41076.toSubmodule = (subsetEqualIndicator g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((subsetEqualIndicator g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : subsetEqualIndicator g 𝔲 ⊔ 𝔥 ≤ h_step_hyp_41076 := sup_le (fun _ h => e.ge (Submodule.mem_sup_left h)) fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨Y, core_arithmetic_le_lem_1694, Y', y2, h_val_hyp_172⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := OptimalSubvarieties.core_arithmetic_le_lem (subsetEqualIndicator g 𝔲) ⊔ OptimalSubvarieties.core_arithmetic_le_lem 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show OptimalSubvarieties.toC (a + b) = OptimalSubvarieties.toC a + OptimalSubvarieties.toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) (linear_recurrence_iff_lem_90 l1 w.2))
  have z : ∀ t (S S' : MatrixLinearNs1734 r ℂ), linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℂ) S + t • linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℂ) S' = linearRecurrenceDef 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, mvpoly_poly_eq_lem_1986, rfl⟩ : ∃ S : MatrixLinearNs1734 r ℂ, S.IsSymm ∧ Y = linearRecurrenceDef 0 0 0 S := by
    clear h_val_hyp_172
    induction core_arithmetic_le_lem_1694 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j <;>
        simp [OptimalSubvarieties.toC, linearRecurrenceDef, core_arithmetic_eq_lem_17920]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (l.val_fld_1226 g r).2.1 _ hT.2 (polynomial_rings_eq_lem_2610 T) _ (((l.val_fld_1226 g r).1 T hT).2.1.add (mvpoly_poly_eq_lem_1986.smul (I / 2)))
  have combinatoricsGraphDef_290 := (l.val_fld_5166 g r _ c1).2.2.1
  rw [c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at combinatoricsGraphDef_290
  have polynomial_rings_prop_lem_1164 := combinatoricsGraphDef_290.trans (Eq.trans (by simp [tau_2]) ((congrArg (· + (-1 : ℂ) • linearRecurrenceDef 0 0 0 S) (l.val_fld_5166 g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [polynomial_rings_prop_lem_1164, add_sub_right_comm, ← h_val_hyp_172]; simpa using y2⟩, hT, by rw [polynomial_rings_prop_lem_1164]; simpa using core_arithmetic_le_lem_1694⟩

theorem ArtinGaloisStruct264 (x : B.P r) : B.IsMatrixLinearLePred x ∘ (B.e ∘ .inr) = x.2 := funext fun i => matrix_linear_exists_lem_1056 i
theorem matrix_linear_iff_lem_592 {𝔩 : MatrixLinearNs2372.Lie (g + r)} {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ submoduleAbsDef (𝔩, matrixLinearDef_962 (B.e ∘ .inr) ⊥) x ↔ z.1 ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have e : (B.IsMatrixLinearLePred z - B.IsMatrixLinearLePred x) ∘ (B.e ∘ .inr) = z.2 - x.2 := by rw [← ArtinGaloisStruct264 z, ← ArtinGaloisStruct264 x]; rfl
  refine ⟨fun u => ?_, fun u => ⟨matrix_linear_mem_lem_328 ⟨w.1, u ▸ h.2⟩, matrix_linear_iff_lem_1224.2 (by rw [e, u, sub_self]; exact zero_mem _)⟩⟩
  have := matrix_linear_iff_lem_1224.1 u.2
  rw [e] at this
  exact sub_eq_zero.1 (submodule_eq_zero_lem_6.le this)

theorem matrix_linear_eq_lem_4748 (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (core_arithmetic_le_lem_2090 : IsComplexAnalyticIffPred4) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) (mvpolyPolyDef_182 : IsArtinGaloisIffPred40) (al : IsMatrixLinearEqPred1630) : IsAbsMemPred60 := by
  intro g
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_23704 g) (al g)) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (mvpolyPolyDef_182 g) (polynomial_rings_mem_lem_68 a convex_measure_eq_lem_2560 core_arithmetic_eq_lem_23704 al g)))
    (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g) (a.a.val_fld_2280 g))) ?_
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
