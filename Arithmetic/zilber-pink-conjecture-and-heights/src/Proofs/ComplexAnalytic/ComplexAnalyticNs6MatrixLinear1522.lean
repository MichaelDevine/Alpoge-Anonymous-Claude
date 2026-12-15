import Proofs.ComplexAnalytic.GCoreArithmeticNs1836
import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmetic100
import Proofs.MatrixLinear.PureShimuraPolynomialRingsEqPart2
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6
open Matrix Complex Filter Topology Metric MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428 MvPolynomial
open OptimalSubvarieties.MatrixLinearNs1428.P (complex_analytic_eq_zero_of_mvpoly_poly_lem)

theorem matrix_linear_prop_lem_1522 {κ : Type} {n : ℕ} {P : Ideal (MvPolynomial κ ℂ)} {j : Fin n → κ} {q : MvPolynomial κ ℂ}
    (h : ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧
      aeval (Fin.cons q fun a => X (j a) : Fin (n + 1) → MvPolynomial κ ℂ) R ∈ P) :
    ComplexAnalyticNs22 (zeroLocus ℂ P) (fun z => z ∘ j) fun z => eval z q := by
  obtain ⟨R, MatrixLinearNs1918, h⟩ := h
  refine ⟨finSuccEquiv ℂ n R, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 MatrixLinearNs1918, fun z hz => ?_⟩
  have matrix_linear_mem_lem_1776 := mem_zeroLocus_iff.1 hz _ h
  rw [zmodDef_250, ← eval_eq_eval_mv_eval', ← matrix_linear_mem_lem_1776, comp_aeval_apply, aeval_eq_eval]
  congr 2
  funext a
  refine Fin.cases ?_ (fun a => ?_) a <;> simp
theorem complex_analytic_eventually_of_mvpoly_poly_lem (val_fld_6506 : MvpolyPolyStruct14) (f1 : PolynomialRingsNs1186) (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) {G : CoreArithmeticNs1034} {m d : Type} [Fintype m] [Fintype d] (U : MatrixLinearNs1134 G m)
    {P : Ideal (MvPolynomial m ℂ)} (IsConvexMeasureExistsPred82 : zeroLocus ℂ P ⊆ U.x '' U.Ω) (i : d → m) (t1 : ComplexAnalyticNs160 (zeroLocus ℂ P) fun z => z ∘ i)
    (t2 : ∀ j, ComplexAnalyticNs22 (zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) : ∃ (polynomial_rings_lt_lem_158 : d → ℂ) (σ : (d → ℂ) → complexAnalyticDef_90 G),
    ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, AnalyticAt ℂ σ w ∧ σ w ∈ U.Ω ∧ U.x (σ w) ∈ zeroLocus ℂ P ∧ U.x (σ w) ∘ i = w := by
  choose R MatrixLinearNs1918 hR using t2
  obtain ⟨Q, hQ⟩ := val_fld_6506 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [MatrixLinearNs1918 j, j.elim])
  have witt_subspace_eq_lem_336 : ∀ z ∈ zeroLocus ℂ P, ∀ j, zmodDef_250 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
    let ⟨_, _, k⟩ := hQ (.inl j)
    complex_analytic_eq_zero_of_mvpoly_poly_lem k (hR j z hz)
  obtain ⟨polynomial_rings_lt_lem_158, σ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := linear_recurrence_eq_lem_228 G m _ U Q _ i (by
    simp only [zeroLocus, Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) IsConvexMeasureExistsPred82 witt_subspace_eq_lem_336 fun w hw => by
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ t1 witt_subspace_eq_lem_336 w hw
    exact ⟨z, zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus P) matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩
  exact ⟨polynomial_rings_lt_lem_158, Prod.fst ∘ σ, ((analyticAt_fst.comp mvpoly_poly_eq_lem_1986).eventually_analyticAt.and polynomial_rings_eq_lem_4406).mono fun w h => ⟨h.1, h.2.1.2.1, h.2.2⟩⟩
theorem complex_analytic_eq_lem_886 (linear_recurrence_eq_lem_486 : MatrixLinearNs2372.F.CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (f2 : MatrixLinearNs1124) {A κ : Type} [Fintype κ] {Y W W' : Set A}
    {θ : A → κ → ℂ} {𝒯} (mvpolyPolyDef_182 : MatrixLinearNs2372.F.ArtinGaloisNs80 Y θ 𝒯) (hW : MatrixLinearNs2372.F.Subvariety Y (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W) (hW' : MatrixLinearNs2372.F.Closed2 Y (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W')
    {core_arithmetic_le_lem_1694 : A} {c₀ : κ} {𝒰 : Finset κ} (s2 : c₀ ∈ 𝒰) (hy : core_arithmetic_le_lem_1694 ∈ W ∩ absProdDef Y θ 𝒰) (ny : core_arithmetic_le_lem_1694 ∉ W') :
    ∃ j : Fin (MatrixLinearNs2372.F.dim Y (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W) → κ, ComplexAnalyticNs160 (W ∩ absProdDef Y θ 𝒰) (fun x => MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ x ∘ j) ∧
      (∀ o, ComplexAnalyticNs22 (W ∩ absProdDef Y θ 𝒰) (fun x => MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ x ∘ j) fun x => cardProdDef θ c₀ 𝒰 x o) ∧
      ∃ R, R ≠ 0 ∧ ∀ x ∈ W ∩ absProdDef Y θ 𝒰, x ∈ W' → eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ x ∘ j) R = 0 := by
  have nz : ∀ x ∈ absProdDef Y θ 𝒰, θ x c₀ ≠ 0 := fun x h => Finset.prod_ne_zero_iff.1 h.2 _ s2
  obtain ⟨k, G, hG, g1, g2⟩ : ∃ (k : ℕ) (G : MvPolynomial κ ℂ), G.IsHomogeneous k ∧ (∀ x ∈ W', eval (θ x) G = 0) ∧
      eval (θ core_arithmetic_le_lem_1694) G ≠ 0 := by
    obtain ⟨T, hT, rfl⟩ := hW'
    by_contra z
    refine ny ⟨hy.2.1, fun f hf => by_contra fun h => ?_⟩
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => hu.2 _ hf, h⟩
  have hr : ∀ x, eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ x) G = (θ x c₀)⁻¹ ^ k * eval (θ x) G := fun x =>
    (congrArg (eval · G) (funext fun i => div_eq_inv_mul _ _)).trans (WittSubspaceNs26.polynomial_rings_eq_of_mvpoly_poly_lem_560 hG _ _)
  have core_arithmetic_eq_zero_lem_70 : ∀ x, eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ x) (∏ k ∈ 𝒰, X k) = (∏ k ∈ 𝒰, θ x k) / θ x c₀ ^ 𝒰.card := fun x => by
    simp [MatrixLinearNs2372.F.linear_recurrence_le_lem, Finset.prod_div_distrib]
  have suppCoeffSumDef_2 : ∀ x ∈ absProdDef Y θ 𝒰, eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ x) (∏ k ∈ 𝒰, X k) ≠ 0 := fun x h =>
    core_arithmetic_eq_zero_lem_70 x ▸ div_ne_zero h.2 (pow_ne_zero _ (nz x h))
  have pr := (((linear_recurrence_eq_lem_500 _ κ _ θ 𝒯 mvpolyPolyDef_182).2 c₀).1 W hW ⟨core_arithmetic_le_lem_1694, hy.1, nz _ hy.2⟩).1
  have rk := (linear_recurrence_eq_lem_486 κ _ pr).1
  rw [← (tensorKronecker _ κ _ θ 𝒯 mvpolyPolyDef_182).2 W c₀ hW ⟨core_arithmetic_le_lem_1694, hy.1, nz _ hy.2⟩] at rk
  generalize MatrixLinearNs2372.F.dim Y (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W = d at rk ⊢
  obtain ⟨j, hj⟩ := (rk d).1 le_rfl
  have witt_subspace_eq_lem_2366 : ∀ x ∈ W ∩ absProdDef Y θ 𝒰, MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ x ∈ zeroLocus ℂ (MatrixLinearNs2372.F.mvpolyPolyIdealDef_66 θ c₀ W) := fun x a =>
    mem_zeroLocus_iff.2 fun p hp => mem_vanishingIdeal_iff.1 hp _ ⟨x, ⟨a.1, nz x a.2⟩, rfl⟩
  have t0 : ComplexAnalyticNs160 (W ∩ absProdDef Y θ 𝒰) fun x => MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ x ∘ j := fun R h =>
    hj R ((pr.mem_or_mem (x := ∏ k ∈ 𝒰, X k) (mem_vanishingIdeal_iff.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨_, -, rfl⟩ := hW.1
      rw [aeval_eq_eval, map_mul, core_arithmetic_eq_zero_lem_70, eval_rename]
      by_cases z : ∏ k ∈ 𝒰, θ x k = 0
      · rw [z, zero_div, zero_mul]
      · exact mul_eq_zero_of_right _ (h x ⟨a.1, a.1.1, z⟩)))).resolve_left fun e => suppCoeffSumDef_2 _ hy.2 (witt_subspace_eq_lem_2366 _ hy _ e))
  have t2 : ∀ k, ComplexAnalyticNs22 (zeroLocus ℂ (MatrixLinearNs2372.F.mvpolyPolyIdealDef_66 θ c₀ W)) (fun z => z ∘ j) fun z => z k := fun k => by
    obtain ⟨R, r⟩ := not_forall.1 fun h => d.not_succ_le_self ((rk _).2 ⟨Fin.cons k j, h⟩)
    have e : aeval (Fin.cons (X k) fun a => X (j a) : Fin (d + 1) → MvPolynomial κ ℂ) = rename (R := ℂ) (Fin.cons k j) :=
      algHom_ext fun a => by refine Fin.cases ?_ (fun a => ?_) a <;> simp
    simpa only [eval_X] using matrix_linear_prop_lem_1522 (q := X k) ⟨R, (not_imp.1 r).2, e ▸ (not_imp.1 r).1⟩
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := f2 κ d _ j pr (fun R h => t0 R fun x a => h _ (witt_subspace_eq_lem_2366 x a)) t2
  refine ⟨j, t0, ?_, (u1 G fun e => mul_ne_zero (pow_ne_zero _ (inv_ne_zero (nz _ hy.2))) g2 ((hr _).symm.trans
    (witt_subspace_eq_lem_2366 _ hy _ e))).imp fun R h => ⟨h.1, fun x a b => h.2 _ (witt_subspace_eq_lem_2366 x a) (by rw [hr, g1 x b, mul_zero])⟩⟩
  rintro (_ | k)
  · obtain ⟨p, p0, hp⟩ := matrix_linear_prop_lem_1522 (j := j) (q := ∏ k ∈ 𝒰, X k) (core_arithmetic_eq_lem_20322 _)
    refine ⟨p.reverse, by simpa using p0, fun x a => ?_⟩
    let _ := invertibleOfNonzero (suppCoeffSumDef_2 x a.2)
    have := (Polynomial.eval₂_reverse_eq_zero_iff _ _ p).2 ((Polynomial.eval₂_eq_eval_map _).trans (hp _ (witt_subspace_eq_lem_2366 x a)))
    beta_reduce at this
    rwa [invOf_eq_inv, core_arithmetic_eq_zero_lem_70, inv_div, Polynomial.eval₂_eq_eval_map] at this
  · exact (t2 k).imp fun _ h => ⟨h.1, fun x a => h.2 _ (witt_subspace_eq_lem_2366 x a)⟩
theorem complex_analytic_eventually_of_mvpoly_poly_lem_6 {ι d E : Type} [Countable ι] [Nonempty ι] [Fintype d] [TopologicalSpace E] {polynomial_rings_lt_lem_158 : d → ℂ} {p : (d → ℂ) → Prop}
    (h : ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, p w) {f : (d → ℂ) → E} {S : ι → Set E} (c : ∀ i, IsClosed (S i))
    (a : ∀ w, p w → ContinuousAt f w ∧ ∃ i, f w ∈ S i) {R : MvPolynomial d ℂ} (MatrixLinearNs1918 : R ≠ 0) :
    ∃ w i, eval w R ≠ 0 ∧ ∀ᶠ v in 𝓝 w, p v ∧ f v ∈ S i := by
  obtain ⟨r, abelianHeightsDef_526, b⟩ := nhds_basis_closedBall.eventually_iff.1 h
  obtain ⟨w, ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩, complexAnalyticDef_128⟩ := (dense_iUnion_interior_of_closed (f := fun i => closedBall polynomial_rings_lt_lem_158 r ∩ f ⁻¹' S i ∪ (ball polynomial_rings_lt_lem_158 r)ᶜ)
    (fun i => (ContinuousOn.preimage_isClosed_of_isClosed (fun w m => (a w (b m)).1.continuousWithinAt) isClosed_closedBall
      (c i)).union isOpen_ball.isClosed_compl) (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
        by_cases m : w ∈ ball polynomial_rings_lt_lem_158 r
        · exact (a w (b (ball_subset_closedBall m))).2.imp fun i k => .inl ⟨ball_subset_closedBall m, k⟩
        · exact ⟨Classical.arbitrary ι, .inr m⟩))).inter_open_nonempty (ball polynomial_rings_lt_lem_158 r ∩ {w | eval w R ≠ 0})
    (isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval R) continuous_const)) (by_contra fun e => MatrixLinearNs1918
      (MvPolynomial.funext fun w => (congrFun ((AnalyticOnNhd.eval_mvPolynomial R).eq_of_eventuallyEq analyticOnNhd_const
        (mem_of_superset (ball_mem_nhds polynomial_rings_lt_lem_158 abelianHeightsDef_526) fun v m => by_contra fun z => e ⟨v, m, z⟩)) w).trans (map_zero _).symm))
  obtain ⟨i, k⟩ := Set.mem_iUnion.1 complexAnalyticDef_128
  exact ⟨w, i, complexAnalyticDef_38, mem_of_superset (inter_mem (isOpen_ball.mem_nhds abelianHeightsDef_260) (mem_interior_iff_mem_nhds.1 k)) fun v m =>
    ⟨b (ball_subset_closedBall m.1), (m.2.resolve_right fun z => z m.1).2⟩⟩

theorem coeffSumDef_2 (linear_recurrence_eq_lem_486 : MatrixLinearNs2372.F.CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (val_fld_6506 : MvpolyPolyStruct14) (f1 : PolynomialRingsNs1186) (f2 : MatrixLinearNs1124) (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (linear_recurrence_iff_lem_14 : MvpolyPolyIdealStruct112) (norm_exists_lem_134 : IsDiffExistsPred10)
    (ub : UniformBounds) : G.IsMatrixEventuallyPred2 := by
  intro D M κ _ θ 𝒯 hM h3 hB c' W W' c₀ V y hW hW' deriv_norm_integral_le_lem h0 _ polynomial_rings_iff_lem_290
  obtain ⟨c, hc⟩ := norm_exists_lem_134 D
  obtain ⟨a, ρ, MatrixLinearNs1262, WittSubspaceNs282, polynomial_rings_eq_lem_4404, h₁, h₂⟩ := hc M
  obtain ⟨core_arithmetic_le_lem_1694, hy1, ny⟩ := Set.not_subset.1 deriv_norm_integral_le_lem
  have x1 : core_arithmetic_le_lem_1694 ∈ D.X := by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact hy1.1
  obtain ⟨T, hT, 𝒰, s1, s2, witt_subspace_eq_lem_2272⟩ := coreArithmeticDef_100 hB.model x1 (h0 core_arithmetic_le_lem_1694 x1 ny)
  obtain ⟨U, -, h_step_hyp_61992, hx, -⟩ := ub D c M a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨P, -, IsConvexMeasureExistsPred82, hiff⟩ := (linear_recurrence_iff_lem_14 _ _ D.X θ 𝒰 _ s2).2 (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨core_arithmetic_le_lem_1694, hy1, witt_subspace_eq_lem_2272⟩
  obtain ⟨j, t1, t2, R, MatrixLinearNs1918, hR⟩ := complex_analytic_eq_lem_886 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 tensorKronecker f2 hB.model hW hW' s2 ⟨hy1, witt_subspace_eq_lem_2272⟩ ny
  generalize MatrixLinearNs2372.F.dim D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W = d at j t1 t2 R MatrixLinearNs1918 hR ⊢
  have hxp : ∀ v, U.x v = cardProdDef θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  obtain ⟨polynomial_rings_lt_lem_158, σ, b⟩ : ∃ (polynomial_rings_lt_lem_158 : Fin d → ℂ) (σ : (Fin d → ℂ) → Fin c.N → ℂ), ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, AnalyticAt ℂ σ w ∧ σ w ∈ c.Ω ∧
      c.pt (σ w) ∈ W ∩ absProdDef D.X θ 𝒰 ∧ MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt (σ w)) ∘ j = w := by
    obtain ⟨polynomial_rings_lt_lem_158, σ, b⟩ := complex_analytic_eventually_of_mvpoly_poly_lem val_fld_6506 f1 linear_recurrence_eq_lem_228 U (P := P) (fun z hz => by
      obtain ⟨x, h, rfl⟩ := IsConvexMeasureExistsPred82 hz
      exact ⟨c.cd x, h_step_hyp_61992 ▸ ⟨(c.bij.2 x h.1).1, by rwa [Set.mem_preimage, (c.bij.2 x h.1).2.1]⟩,
        by rw [hxp, (c.bij.2 x h.1).2.1]⟩) (some ∘ j) (fun R h => t1 R fun x a => h (cardProdDef θ c₀ 𝒰 x) ((hiff x a.2).2 a.1)) fun o =>
      (t2 o).imp fun _ h => ⟨h.1, fun z hz => by
        obtain ⟨x, k, rfl⟩ := IsConvexMeasureExistsPred82 hz
        exact h.2 x ⟨(hiff x k).1 hz, k⟩⟩
    refine ⟨polynomial_rings_lt_lem_158, σ, b.mono fun w h => ?_⟩
    have k := h_step_hyp_61992.subset h.2.1
    rw [hxp] at h
    exact ⟨h.1, k.1, ⟨(hiff _ k.2).1 h.2.2.1, k.2⟩, h.2.2.2⟩
  have : Countable (CoreArithmeticNs1920 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrixLinearDef_768 D.n) := Units.val_injective.countable
  obtain ⟨w, γ, abelianHeightsDef_260, complexAnalyticDef_38⟩ := complex_analytic_eventually_of_mvpoly_poly_lem_6 b (f := fun w => c.pt (σ w)) (S := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => {x | arithmeticAction γ.1⁻¹ x - y ∈ matrixLinearDef_666 V})
    (fun γ => (matrixLinearDef_666 V).closed_of_finiteDimensional.preimage ((continuous_const.matrix_mulVec continuous_id).sub
      continuous_const)) (fun w h => ⟨(c.matrix_linear_eq_lem_6810.1 _ h.2.1).continuousAt.comp h.1.continuousAt, by
        obtain ⟨γ, k, x, m, e⟩ := polynomial_rings_iff_lem_290 h.2.2.1.1
        exact ⟨⟨γ, k⟩, by rw [Set.mem_setOf_eq, e, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]; exact m.2⟩⟩) MatrixLinearNs1918
  have complexAnalyticDef_128 := complexAnalyticDef_38.self_of_nhds.1
  have ev := (show Tendsto (w + ·) (𝓝 0) (𝓝 w) from (continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually complexAnalyticDef_38
  obtain ⟨A, hA⟩ := c'.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c'.op.2.2.2.1)
  have norm_exists_lem_166 := fun v h => c'.bij.2 _ (c.bij.1 v h).1
  refine ⟨γ, γ.2, j, fun τ => c'.cd (c.pt (σ (w + τ))), (((A ∘ₗ c.B.mulVecLin).toContinuousLinearMap.analyticAt _).comp
    (AnalyticAt.comp_of_eq (f := (w + ·)) complexAnalyticDef_128.1 (analyticAt_const.add analyticAt_id) (add_zero w))).congr
    (ev.mono fun τ h => ?_), ?_⟩
  · exact (congrArg A ((norm_exists_lem_166 _ h.1.2.1).2.2.trans (c.co h.1.2.1)).symm).trans (LinearMap.congr_fun hA _)
  simp only [add_zero, (norm_exists_lem_166 _ complexAnalyticDef_128.2.1).2.1]
  refine ⟨(norm_exists_lem_166 _ complexAnalyticDef_128.2.1).1, fun k => abelianHeightsDef_260 (complexAnalyticDef_128.2.2.2 ▸ hR _ complexAnalyticDef_128.2.2.1 k), ev.mono fun τ h => ?_⟩
  rw [(norm_exists_lem_166 _ h.1.2.1).2.1]
  exact ⟨⟨h.1.2.2.1.1, _, ⟨WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (WittSubspaceNs1056.combinatorics_graph_le_lem_676 (inv_mem γ.2)) h.1.2.2.1.2.1, h.2⟩, by
    rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, mul_inv_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]⟩, fun i => (congrFun h.1.2.2.2 i).trans
      (congrArg (· + τ i) (congrFun complexAnalyticDef_128.2.2.2 i).symm)⟩

end PureShimura.ComplexAnalyticNs6
