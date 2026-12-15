import Proofs.MatrixLinear.MixedShimuraNormIntegralEq
import Proofs.MatrixLinear.NMatrixLinearExists
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticExists
import Proofs.PolynomialRings.OptimalSubvarietiesPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L CoreArithmeticNs3622 MatrixLinearNs2372.F Module Matrix Metric Filter Topology MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ComplexAnalyticNs154 IsMvpolyPolyMatrixExistsPred142 ArtinGaloisNs1088)
open OptimalSubvarieties (ConvexMeasureNs412.mono ConvexMeasureNs412.core_arithmetic_eq_lem_264 subsetEqualIndicator)
open OptimalSubvarieties.N (analytic_exists_lem_6 analytic_eventually_lem_2 analytic_iff_lem submoduleSubmoduleDef matrix_linear_prop_lem_2336 abelian_heights_eventually_lem_10 artin_galois_iff_lem_696 artin_galois_subset_lem_16)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}

theorem polynomial_rings_eq_lem_1026 (x₀ : CoreArithmeticStruct38) (h : p ∈ B.X r) (h' : z ∈ B.X r) (e : diff_deriv_eq_lem p = diff_deriv_eq_lem z) : p = z := by
  have c := ((x₀.ch B.D).1 _ N.PolynomialRingsNs328.sumDef_200).2
  have u := (x₀.aut B.D).2.2 _ N.PolynomialRingsNs328.sumDef_200
  have e' : B.D.co B.D.y₀ p.2 = B.D.co B.D.y₀ z.2 := funext fun i => congrFun e (.inr i)
  exact Prod.ext (Matrix.ext fun i j => congrFun e (.inl (i, j)))
    ((u.2.2.2 _ _ ((x₀.aut B.D).1 _ (u.2.1 _ (c _ h'.2).1)) (c _ h'.2).2.1).1 _ (e' ▸ (c _ h.2).2.1))
theorem polynomial_rings_mem_lem_400 (h : ArtinGaloisNs2220 x) : ComplexAnalyticNs154 fun t => diff_deriv_eq_lem (x t) := Sum.rec h.1.1 h.2.1
theorem matrix_linear_mem_lem_678 (h : ArtinGaloisNs2220 x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem polynomial_rings_eq_lem_5254 (h : ArtinGaloisNs2220 x) {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) : ComplexAnalyticNs154 fun t => θ (x t).2 := fun i =>
  let ⟨_, u, v⟩ := (b.artin_galois_prop_lem_1672 i).1
  (u.comp (differentiableOn_pi.2 h.2.1) fun t m => ⟨_, h.2.2.1 t m, rfl⟩).congr fun t m => v _ (h.2.2.1 t m)
theorem polynomial_rings_exists_lem_758 (x₀ : CoreArithmeticStruct38) (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) (h : ArtinGaloisNs2220 x) {P : B.P r → Prop} (hP : ∀ᶠ t in 𝓝 0, P (x t)) : ∃ x' : ℂ → B.P r, ArtinGaloisNs2220 x' ∧
    x 0 = x' 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (x' t)) ∧ (∀ n, IsMvpolyPolyMatrixExistsPred142 n (fun t => diff_deriv_eq_lem (x t)) → IsMvpolyPolyMatrixExistsPred142 n fun t => diff_deriv_eq_lem (x' t)) ∧
      ∀ l p, ArtinGaloisNs1668 l p → (∀ t ∈ ball (0 : ℂ) 1, x' t ∈ submoduleAbsDef l p) → ∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleAbsDef l p := by
  obtain ⟨ρ, r1, r2⟩ := submoduleSubmoduleDef hP
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  refine ⟨fun t => x (ρ * t), ⟨⟨matrix_linear_prop_lem_2336 h.1.1 fun t h => (r1 t h).2, fun t a => h.1.2 _ (r1 t a).2⟩, matrix_linear_prop_lem_2336 h.2.1 fun t h => (r1 t h).2,
    fun t a => h.2.2.1 _ (r1 t a).2, ?_⟩, by simp, fun t a => (r1 t a).1,
    fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun l p a b t m => ?_⟩
  · by_contra! a
    obtain ⟨t, t1, t2⟩ := h.2.2.2
    exact t2 (polynomial_rings_eq_lem_1026 x₀ (matrix_linear_mem_lem_678 h t t1) (matrix_linear_mem_lem_678 h 0 z0) (funext fun i => (analytic_exists_lem_6 (polynomial_rings_mem_lem_400 h) i).eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => diff_deriv_eq_lem (x 0) i) analyticOnNhd_const (convex_ball _ _).isPreconnected z0
      ((r2 (x · = x 0) (by simpa using a)).mono fun s e => by simp only [e]) t1))
  · obtain ⟨_, rfl, e⟩ := core_arithmetic_le_lem_1308 g r B Unit (ball 0 1) (fun w => x (w ())) {submoduleAbsDef l p} isOpen_ball
      ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)) (analyticOnNhd_pi_iff.2 fun i => analytic_eventually_lem_2 (analytic_exists_lem_6 (polynomial_rings_mem_lem_400 h) i))
      (Set.image_subset_iff.2 fun _ hw => matrix_linear_mem_lem_678 h _ (analytic_iff_lem.1 hw)) (Set.countable_singleton _) (fun _ e => ⟨l, p, a, e⟩)
      ⟨0, mem_ball_self one_pos, ((continuous_apply ()).tendsto (0 : Unit → ℂ)).eventually
        (p := (x · ∈ ⋃₀ {submoduleAbsDef l p})) (by simpa using r2 (x · ∈ submoduleAbsDef l p) b)⟩
    exact e ⟨fun _ => t, analytic_iff_lem.2 m, rfl⟩
theorem polynomial_rings_eq_lem_2892 (a : CoreArithmeticStruct268) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (h : ArtinGaloisNs2220 x) (n : ArtinGaloisNs1668 l (x 0)) (s : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleAbsDef l (x 0)) :
    IsMvpolyPolyMatrixExistsPred142 (0 + finrankDef_12 l (x 0)) fun t => diff_deriv_eq_lem (x t) := by
  obtain ⟨-, e, -, 𝒬, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := sqrtNormIntegralDef g r B l _ n
  rw [← e]
  exact N.finrank_prop_of_submodule_lem (S := {u | ∃ z ∈ submoduleAbsDef l (x 0), u = Sum.elim Empty.elim (diff_deriv_eq_lem z)}) a.G.f.val_fld_2238 (w := fun _ => Empty.elim) (·.elim)
    (polynomial_rings_mem_lem_400 h) (fun j => (j 0).elim) (fun t m => ⟨_, s t m, rfl⟩) fun Δ u => core_arithmetic_exists_lem_182 Δ fun P m => u _ (N.mvpoly_poly_abs_mem_lem_16 N.matrix_linear_eq_lem_3480 P) (by
      rintro _ ⟨z, w, rfl⟩; exact witt_subspace_eq_lem_336 P m z w)
theorem polynomial_rings_le_lem_1016 (l1 : IsFinrankIffPred4) (h : ArtinGaloisNs1668 l p) (h' : ArtinGaloisNs1668 k p) (s : submoduleAbsDef l p ⊆ submoduleAbsDef k p) : finrankDef_12 l p ≤ finrankDef_12 k p :=
  ((((((l1 g r B).2 l p).2 h).2.2.2 k h').2.2.2.1 s).trans_eq (by rw [inf_comm])).trans ((((l1 g r B).2 k p).2 h').2.2.2 l h).2.2.1
theorem polynomial_rings_subset_lem_54 (h : l ≤ k) : submoduleAbsDef l p ⊆ submoduleAbsDef k p := fun _ u => ⟨OptimalSubvarieties.submodule_exists_lem_20 h.1 _ u.1, submodule_exists_lem_20 h.2 u.2⟩
theorem finrank_matrix_eq_lem_8 (a : CoreArithmeticStruct268) (IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) (h : ArtinGaloisNs1668 l p) : ArtinGaloisNs1668 (subsetEqualIndicator g 𝔲 ⊔ l.1, l.2) p ∧
    finrankDef_12 (subsetEqualIndicator g 𝔲 ⊔ l.1, l.2) p + OptimalSubvarieties.finrankDef_12 (subsetEqualIndicator g 𝔲 ⊓ l.1) p.1 = finrankDef_12 l p + OptimalSubvarieties.finrankDef_12 (subsetEqualIndicator g 𝔲) p.1 := by
  have nu := (((a.l.val_fld_3830 g r).2.2 _ h.1.1).2.2.2.2.2 𝔲 IsMatrixSumEqPred2).2.1
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := ((a.l.val_fld_546 g r _ _ nu).2.2.2.1 _ h.1).2.2.2.2 (OptimalSubvarieties.N.artin_galois_le_lem_684 a.l 𝔲 h.1.2.1)
  have e : mvpoly_poly_coeff_ne_zero_lem (subsetEqualIndicator g 𝔲 ⊔ l.1) = mvpoly_poly_coeff_ne_zero_lem l.1 := le_antisymm ((matrix_linear_le_lem_2196 ((sup_le_sup_right (matrix_linear_le_lem_330 a nu.2.1).1 _).trans
    (matrix_linear_eq_lem_3176 a h.1.2.1).le)).trans (matrix_linear_le_lem_1710 a)) (matrix_linear_le_lem_2196 le_sup_right)
  have abelian_heights_eq_lem_2914 := (matrix_linear_le_lem_1010 a m1).2.1
  have val_fld_1812 := (matrix_linear_le_lem_1010 a h.1).2.1
  refine ⟨⟨m1, h.2⟩, ?_⟩
  rw [submodule_mem_lem_382 a h.1.2.1, submodule_mem_lem_382 (l := (subsetEqualIndicator g 𝔲 ⊔ l.1, l.2)) a m1.2.1, show mvpoly_poly_le_of_submodule_lem (B := B) (subsetEqualIndicator g 𝔲 ⊔ l.1, l.2) = mvpoly_poly_le_of_submodule_lem l by
    simp only [mvpoly_poly_le_of_submodule_lem, matrix_det_eq_lem, e]]
  rw [e] at abelian_heights_eq_lem_2914
  dsimp only
  omega
theorem polynomial_rings_eq_lem_7390 {κ κ' κ₂ : Type} {u : κ → ℂ} {v : κ' → ℂ} {w : κ₂ → ℂ} {i₀ j₀} (hu : u i₀ ≠ 0) (core_arithmetic_eq_lem_15176 : v j₀ ≠ 0) (h : OptimalSubvarieties.IsComplexAnalyticEqPred292 ⊥ u w) :
    OptimalSubvarieties.IsComplexAnalyticEqPred292 ⊥ (fun i : κ × κ' => u i.1 * v i.2) fun i : κ₂ × κ' => w i.1 * v i.2 := fun c₀ c => by
  have m : ∀ i j : κ × κ', u i.1 * v i.2 / (u j.1 * v j.2) ∈ OptimalSubvarieties.polynomialRingsDef_528 ⊥ fun i : κ × κ' => u i.1 * v i.2 := fun i j =>
    (le_sup_right (a := (⊥ : Subfield ℂ))) (Subfield.subset_closure ⟨j, i, rfl⟩)
  have le : OptimalSubvarieties.polynomialRingsDef_528 ⊥ u ≤ OptimalSubvarieties.polynomialRingsDef_528 ⊥ fun i : κ × κ' => u i.1 * v i.2 := sup_le bot_le (Subfield.closure_le.2 fun _ ⟨i, j, e⟩ => by
    rw [e, ← mul_div_mul_right _ _ core_arithmetic_eq_lem_15176]; exact m (j, j₀) (i, j₀))
  rw [mul_div_mul_comm, ← mul_div_mul_left (v c.2) _ hu]
  exact ((h c₀.1 c.1).ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ) (RingHom.injective _) rfl).mul
    (isAlgebraic_algebraMap (⟨_, m (i₀, c.2) (i₀, c₀.2)⟩ : OptimalSubvarieties.polynomialRingsDef_528 ⊥ _))

set_option maxHeartbeats 800000 in
theorem polynomial_rings_eq_lem_4232 (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred) (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) (mvpolyPolyDef_182 : IsArtinGaloisIffPred40) (as : IsArtinGaloisExistsPred542) (al : IsMatrixLinearEqPred1630) : IsWittSubspaceMemPred10 := fun g =>
    ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g) (al g)) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (as g) (mvpolyPolyDef_182 g)))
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
