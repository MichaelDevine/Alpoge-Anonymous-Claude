import Proofs.ArtinGalois.OptimalSubvarietiesMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem polynomial_rings_exists_lem_756 (G : PolynomialRingsStruct232) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : F.ArtinGaloisNs80 X θ 𝒯)
    {T : ℂ → A} (matrix_linear_eq_lem_12938 : ComplexAnalyticNs154 fun t => θ (T t)) {i₀ : κ} (h1 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ X ∧ θ (T t) i₀ ≠ 0) : ∃ W,
      F.Subvariety X (F.polynomial_rings_iff_lem_218 θ) W ∧ T 0 ∈ W ∧ (∀ V, F.Closed2 X (F.polynomial_rings_iff_lem_218 θ) V → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V) → W ⊆ V) ∧
        IsMvpolyPolyMatrixExistsPred142 (F.dim X (F.polynomial_rings_iff_lem_218 θ) W) fun t => F.linear_recurrence_le_lem θ i₀ (T t) := by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := G.f.val_fld_1576 _ _ _ θ 𝒯 m
  have hW := linear_recurrence_eq_lem_486 (T '' ball 0 1) (Set.image_subset_iff.2 fun t h => (h1 t h).1) ⟨_, 0, z0, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, P', -, -, rfl⟩ h
    simp only [Set.forall_mem_image] at h ⊢
    exact (mvpoly_poly_tot_deg_exists_lem_30 matrix_linear_eq_lem_12938 P).eq_zero_or_eq_zero_of_mul_eq_zero (mvpoly_poly_tot_deg_exists_lem_30 matrix_linear_eq_lem_12938 P') h (convex_ball _ _).isPreconnected)
  have abelianHeightsDef_260 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ {τ ∈ X | ∀ f ∈ F.polynomial_rings_iff_lem_218 θ, (∀ y ∈ T '' ball 0 1, f y = 0) → f τ = 0} :=
    fun t h => ⟨(h1 t h).1, fun f _ h' => h' _ ⟨t, h, rfl⟩⟩
  refine ⟨_, hW, abelianHeightsDef_260 0 z0, ?_, fun j => ?_⟩
  · rintro _ ⟨𝓕, h1, rfl⟩ h τ hτ
    exact ⟨hτ.1, fun f hf => hτ.2 f (h1 hf) (Set.forall_mem_image.2 fun t ht => (h t ht).2 f hf)⟩
  by_contra h
  refine Nat.not_succ_le_self _ ((((G.f.val_fld_2068 _ _ ((linear_recurrence_eq_lem_500 i₀).1 _ hW ⟨_, abelianHeightsDef_260 0 z0, (h1 0 z0).2⟩).1).1 _).2 ⟨j, fun R hR =>
    by_contra fun h0 => h ⟨R, h0, fun t ht => ?_⟩⟩).trans_eq ((G.f.val_fld_4112 _ _ _ θ 𝒯 m).2 _ i₀ hW ⟨_, abelianHeightsDef_260 0 z0, (h1 0 z0).2⟩).symm)
  have := hR _ ⟨_, ⟨abelianHeightsDef_260 t ht, (h1 t ht).2⟩, rfl⟩
  rwa [aeval_rename] at this
theorem polynomial_rings_exists_lem_770 (l : coreArithmeticDef_1042) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {𝔩 : Lie (g + r)} {p : ArtinGaloisNs1088 (g + r)} (a1 : ArtinGaloisNs1668 𝔩 p) :
    ∃ 𝔥, ConvexMeasureNs1540 𝔥 p ∧ subsetEqualIndicator g 𝔲 ≤ 𝔥 ∧ 𝔩 ≤ 𝔥 ∧ finrankDef_12 𝔥 p + finrankDef_12 (𝔩 ⊓ tensorLiouvilleDef_70 𝔲 p) p ≤ finrankDef_12 𝔩 p + finrankDef_12 (tensorLiouvilleDef_70 𝔲 p) p := by
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := ((l.val_fld_3830 g r).2.2 _ a1.1).2.2.2.2.2 𝔲 hu
  have abelian_heights_eq_lem_2914 := ((l.val_fld_546 g r _ _ a1).2.2.2.1 _ (m1.matrix_linear_prop_lem_2132 l)).1
  have val_fld_1812 := fun 𝔨 (h : ArtinGaloisNs1668 𝔨 p) => ((l.val_fld_546 g r _ _ log_sum_prod_exists_lem).2.2.2.1 _ h).2.2.2.2 (artin_galois_le_lem_684 l 𝔲 h.2.1)
  obtain ⟨val_fld_5106, val_fld_2816⟩ := val_fld_1812 _ a1
  obtain ⟨val_fld_4138, val_fld_5732⟩ := ((l.val_fld_546 g r _ _ val_fld_5106).2.2.2.1 _ (m1.matrix_linear_prop_lem_2132 l)).2.2.2.2 (sup_le
    ((((l.val_fld_3830 g r).2.2 _ a1.1).2.2.2.1 _ val_fld_5106.2.1).1 val_fld_5106) (le_sup_left.trans (LieSubalgebra.le_normalizer _)))
  have n1 := (val_fld_1812 _ abelian_heights_eq_lem_2914).2
  have polynomial_rings_not_lem_24 := finrank_submodule_le_lem_6 (inf_le_inf_left (subsetEqualIndicator g 𝔲) (inf_le_left (a := 𝔩) (b := tensorLiouvilleDef_70 𝔲 p))) p
  have convexMeasureDef_106 := finrank_submodule_le_lem_6 (show subsetEqualIndicator g 𝔲 ⊔ 𝔩 ⊓ tensorLiouvilleDef_70 𝔲 p ≤ (subsetEqualIndicator g 𝔲 ⊔ 𝔩) ⊓ tensorLiouvilleDef_70 𝔲 p from
    le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right)) p
  exact ⟨_, m1.up le_sup_right val_fld_4138.2.1, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, by omega⟩
theorem polynomial_rings_exists_lem_758 (l : coreArithmeticDef_1042) {T₁ : ℂ → ArtinGaloisNs1088 (g + r)} (h : IsTensorLiouvilleMemPred8 T₁) {P : ArtinGaloisNs1088 (g + r) → Prop} (hP : ∀ᶠ t in 𝓝 0, P (T₁ t))
    (hn : ∃ t ∈ ball (0 : ℂ) 1, T₁ t ≠ T₁ 0) : ∃ T : ℂ → ArtinGaloisNs1088 (g + r), IsTensorLiouvilleMemPred8 T ∧ T₁ 0 = T 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (T t)) ∧
      (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧ (∀ a, IsMvpolyPolyMatrixExistsPred142 a (artinGaloisDef_934 T₁) → IsMvpolyPolyMatrixExistsPred142 a (artinGaloisDef_934 T)) ∧ ∀ 𝔩 p, ArtinGaloisNs1668 𝔩 p →
        (∀ t ∈ ball (0 : ℂ) 1, T t ∈ submoduleAbsDef 𝔩 p) → ∀ t ∈ ball (0 : ℂ) 1, T₁ t ∈ submoduleAbsDef 𝔩 p := by
  obtain ⟨ρ, r1, r2⟩ := submoduleSubmoduleDef hP
  refine ⟨fun t => T₁ (ρ * t), ⟨matrix_linear_prop_lem_2336 h.1 fun t h => (r1 t h).2, fun t a => h.2 _ (r1 t a).2⟩, by simp, fun t a => (r1 t a).1,
    ?_, fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun 𝔩 p a b =>
      artin_galois_mem_lem_362 l h a (r2 (T₁ · ∈ submoduleAbsDef 𝔩 p) b)⟩
  by_contra! a
  obtain ⟨t, t1, t2⟩ := hn
  exact t2 ((analytic_eq_lem_24 h).eqOn_of_preconnected_of_eventuallyEq (g := fun _ i j => T₁ 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (r2 (T₁ · = T₁ 0) (by simpa using a)) t1)
theorem abelian_heights_eventually_lem_10 {κ : Type} {f : ℂ → κ → ℂ} (h : ComplexAnalyticNs154 f) {i : κ} (h0 : f 0 i ≠ 0) : ∀ᶠ t in 𝓝 0, f t i ≠ 0 :=
  (analytic_exists_lem_6 h i 0 (mem_ball_self one_pos)).continuousAt.eventually_ne h0
end N
open N

theorem polynomial_rings_eq_lem_6072 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (a : CoreArithmeticNs1604) : IsMatrixLinearExistsPred444 := fun g =>
    ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_284 g) (b.val_fld_5582 g)) (a.val_fld_2280 g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ha⟩, as⟩ r 𝔲 D V Z T₁ hV hT₁ hO IsConvexMeasureExistsPred82 hn hr => by
  obtain ⟨c₀, hc⟩ := ((b.val_fld_5832 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.matrix_linear_ne_zero_of_matrix_lem_2 hO.1)
  have c1 := artin_galois_eq_lem_3802 b hT₁ M
  obtain ⟨T, hT, e0, h1, h2, h3, h4⟩ := polynomial_rings_exists_lem_758 l hT₁ (P := fun p => (co M p (none, c₀) ≠ 0 ∧ prod_eq_lem_2 D.α (co M p) i₀ ≠ 0) ∧
    (∀ i, prod_eq_lem_2 Z.β (co M p) i ≠ 0 ∧ prod_eq_lem_2 Z.β' (co M p) i ≠ 0) ∧ p ∈ V ∩ Z.Z) (((abelian_heights_eventually_lem_10 c1 hc).and (abelian_heights_eventually_lem_10 (artin_galois_iff_lem_696 c1 D.α) hi)).and
      ((eventually_all.2 fun i => (abelian_heights_eventually_lem_10 (artin_galois_iff_lem_696 c1 Z.β) (hO.2 i).1).and (abelian_heights_eventually_lem_10 (artin_galois_iff_lem_696 c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) IsConvexMeasureExistsPred82))) hn
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT h2 fun t h => (h1 t h).1.1
  rw [e0] at hr ⊢
  have c2 := artin_galois_eq_lem_3802 b hT M
  have matrix_linear_eq_lem_12938 : ComplexAnalyticNs154 fun t => D.θ (T t) := artin_galois_iff_lem_696 c2 D.α
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ := polynomial_rings_exists_lem_756 G (θ := D.θ) D.model matrix_linear_eq_lem_12938 fun t h => ⟨hT.2 t h, (h1 t h).1.2⟩
  have combinatoricsGraphDef_634 : ComplexAnalyticNs154 fun t => F.linear_recurrence_le_lem D.θ i₀ (T t) := fun i => (matrix_linear_eq_lem_12938 i).fun_div (matrix_linear_eq_lem_12938 i₀) fun t h => (h1 t h).1.2
  have combinatoricsGraphDef_290 : ComplexAnalyticNs154 fun t => F.linear_recurrence_le_lem (co M) (none, c₀) (T t) := fun i => (c2 i).fun_div (c2 _) fun t h => (h1 t h).1.1
  have h_le_hyp_11112 := (G.f.val_fld_4174 _ _ _ _ _ combinatoricsGraphDef_634 combinatoricsGraphDef_290 complexAnalyticDef_66).2 fun j => mvpoly_poly_exists_lem_68 k combinatoricsGraphDef_634 (f := fun t => F.linear_recurrence_le_lem (co M) (none, c₀) (T t) j)
    (fun _ => combinatoricsGraphDef_290 j) fun t ht => artin_galois_eq_lem_3316 (x := D.θ (T t)) (h1 t ht).1.2
      (((b.val_fld_2866 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2 _ j)
  have polynomial_rings_le_lem_1056 := a3 (0 + finrankDef_12 𝔩 (T 0)) _ (finrank_prop_of_submodule_lem_4 G (w := fun _ => Empty.elim) (·.elim) hT.1 (fun j => (j 0).elim)
    fun Δ h => artin_galois_mem_lem_614 l h a1 a2) h_le_hyp_11112
  have polynomial_rings_le_lem_1128 := a3 _ _ (h3 _ (hr 𝔩 a1 (h4 _ _ a1 a2))) h_le_hyp_11112
  obtain ⟨𝔥, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := polynomial_rings_exists_lem_770 l D.symm a1
  have polynomial_rings_le_lem_1756 := (ha r 𝔲 D).2 _ _ n1 polynomial_rings_not_lem_24
  have polynomial_rings_le_lem_1080 := TensorLiouvilleNs16.finrank_eq_lem_24 l (ha r 𝔲 D) a1.1
  have val_fld_6070 : D.PolynomialRingsNs272 _ := ⟨_, _, n1, polynomial_rings_not_lem_24, rfl⟩
  refine ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128 V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => (D.tensor_liouville_le_lem_152 G (((ha r 𝔲 D).1.least τ
    (artin_galois_subset_lem_16 abelianHeightsDef_260.1 hτ)).2 ⟨val_fld_6070, complexAnalyticDef_128 _ ((ha r 𝔲 D).1.sub _ val_fld_6070).1.1 (fun t h => artin_galois_mem_lem_1248 _ (submodule_exists_lem_20 convexMeasureDef_106 _ (a2 t h))) hτ⟩)).trans ?_⟩
  simp only [TensorLiouvilleNs16.matrixLinearDef_510, TensorLiouvilleNs16.polynomial_rings_iff_lem_218] at polynomial_rings_le_lem_1756 polynomial_rings_le_lem_1080 ⊢
  omega
end OptimalSubvarieties
