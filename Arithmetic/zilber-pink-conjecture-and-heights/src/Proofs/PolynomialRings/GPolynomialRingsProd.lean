import Proofs.ComplexAnalytic.ATensorLiouvilleStruct26
import Proofs.ArtinGalois.MixedShimuraArtinGaloisEqPart2
import Proofs.ComplexAnalytic.ComplexAnalyticNs6MatrixLinear1522
import Proofs.TensorLiouville.GHom
import Proofs.PolynomialRings.FinitelyGeneratedOfDegreAbsNeZero
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticEqPart8
import Proofs.ComplexAnalytic.MatrixLinearNs1428MvpolyPolyCard
import Proofs.ComplexAnalytic.MatrixLinearNs1428ProdNeZero
import Proofs.ComplexAnalytic.PPolynomialRingsNs712

set_option autoImplicit false
noncomputable section
namespace MixedShimura.G
open Matrix MvPolynomial Filter Topology Metric PureShimura MixedShimura.A CoreArithmeticNs3622
open MatrixLinearNs2372.MatrixLinearNs1428 (sym mvpolyPolySuppDef_10 ComplexAnalyticNs22)
open OptimalSubvarieties.MatrixLinearNs1428 (absProdDef cardProdDef)
open MatrixLinearNs2372.F (linear_recurrence_le_lem polynomial_rings_iff_lem_218)

theorem polynomial_rings_prop_of_prod_lem_14 {E d κ : Type} {D : Set E} {a : E → d → ℂ} {θ : E → κ → ℂ} {c : κ} {𝒰 : Finset κ} (m : c ∈ 𝒰)
    (h : ∀ k, ComplexAnalyticNs22 D a (linear_recurrence_le_lem θ c · k)) (n : ∀ v ∈ D, ∏ k ∈ 𝒰, θ v k ≠ 0) (o) : ComplexAnalyticNs22 D a (cardProdDef θ c 𝒰 · o) := by
  have e : ∀ x, eval (linear_recurrence_le_lem θ c x) (∏ k ∈ 𝒰, .X k) = (∏ k ∈ 𝒰, θ x k) / θ x c ^ 𝒰.card := fun x => by simp [linear_recurrence_le_lem, Finset.prod_div_distrib]
  obtain ⟨r1, -, -, r2, -⟩ := ComplexAnalyticNs6.core_arithmetic_eq_lem_14374 _ _ D a
  rcases o with _ | k
  exacts [by simpa only [e, inv_div, cardProdDef, Option.elim] using r2 _ (r1 _ _ (∏ k ∈ 𝒰, .X k) h) fun v u => (e v).trans_ne (div_ne_zero (n v u)
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.1 (n v u) c m))), h k]
variable {g r L M : ℕ} {B : CoreArithmeticNs3622 g} (G : PolynomialRingsNs1390 B r L M)
theorem artin_galois_mem_lem_414 {v} (h : v ∈ G.polynomial_rings_eq_lem_2166.X) : G.IsConvexMeasureExistsPred2 v ∈ B.X r := ⟨h.1, (G.c.bij.1 _ h.2).1⟩
theorem polynomial_rings_exists_lem_266 {z} (h : z ∈ B.X r) : ∃ v ∈ G.polynomial_rings_eq_lem_2166.X, G.IsConvexMeasureExistsPred2 v = z :=
  have e := MatrixLinearNs2372.MatrixLinearNs1428.matrix_eq_lem_2478 h.1.1
  ⟨Sum.elim (mvpolyPolySuppDef_10 z.1) (G.c.cd z.2), ⟨(congrArg (· ∈ OptimalSubvarieties.absDef_574 g r) e).mpr h.1, (G.c.bij.2 _ h.2).1⟩, Prod.ext e (G.c.bij.2 _ h.2).2.1⟩
theorem polynomial_rings_eq_lem_4658 {v} (h : v ∈ G.polynomial_rings_eq_lem_2166.X) : AnalyticAt ℂ (fun v => diff_deriv_eq_lem (G.IsConvexMeasureExistsPred2 v)) v :=
  polynomial_rings_eq_lem_1434 (.pi fun p => MatrixLinearNs2372.MatrixLinearNs1428.cont_lt_lem_4 (polynomial_rings_eq_lem_1000 _ v) p.1 p.2) (matrix_mem_lem_30 (f := fun v => B.D.co B.D.y₀ (G.c.pt v)) _
    (((LinearMap.toContinuousLinearMap G.c.B.mulVecLin).analyticAt _).congr
      (mem_of_superset (G.c.op.1.mem_nhds h.2) fun _ u => (G.c.co u).symm)))
instance {m : Type} [Finite m] : Countable (Matrix m m ℤ) := inferInstanceAs (Countable (m → m → ℤ))
instance {n : ℕ} : Countable (matrixLinearDef_768 n) := Units.val_injective.countable

theorem deriv_norm_le_lem_2 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (j : IsAnalyticDetDerivLePred) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) {c h_step_hyp_5426} (tac_step_4 : OptimalSubvarieties.CoreArithmeticNs3170 g M c h_step_hyp_5426) (G : PolynomialRingsNs1390 B r M M) {κ : Type} [Fintype κ]
    {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {𝒯 h_step_hyp_59978} (hM : 0 < M) (h3 : 3 ∣ M) (hB : B.D.Base M θ 𝒯) {Θ} (h_step_hyp_55546 : Θ = artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) (mvpolyPolyDef_182 : MatrixLinearNs2372.F.ArtinGaloisNs80 (B.X r) Θ h_step_hyp_59978)
    {W W' c₀ l y} (hW : MatrixLinearNs2372.F.Subvariety (B.X r) (polynomial_rings_iff_lem_218 Θ) W) (hW' : MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 Θ) W') (deriv_norm_integral_le_lem : ¬ W ⊆ W')
    (h0 : ∀ x ∈ B.X r, x ∉ W' → Θ x c₀ ≠ 0) (matrix_linear_prop_lem_2132 : ArtinGaloisNs1668 l y) (polynomial_rings_iff_lem_290 : W ⊆ abelian_heights_le_lem_94 M (submoduleAbsDef l y)) : ∃ l' y', ArtinGaloisNs1668 l' y' ∧ finrankDef_12 l' y' = finrankDef_12 l y ∧
      submoduleAbsDef l' y' ⊆ abelian_heights_le_lem_94 M (submoduleAbsDef l y) ∧ ∃ (i : Fin (MatrixLinearNs2372.F.dim (B.X r) (polynomial_rings_iff_lem_218 Θ) W) → _) (s : (Fin (MatrixLinearNs2372.F.dim (B.X r) (polynomial_rings_iff_lem_218 Θ) W) → ℂ) → ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166),
      AnalyticAt ℂ s 0 ∧ G.IsConvexMeasureExistsPred2 (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (s τ ∈ G.polynomial_rings_eq_lem_2166.X ∧ G.IsConvexMeasureExistsPred2 (s τ) ∈ W ∩ submoduleAbsDef l' y') ∧
        ∀ k, linear_recurrence_le_lem Θ c₀ (G.IsConvexMeasureExistsPred2 (s τ)) (i k) = linear_recurrence_le_lem Θ c₀ (G.IsConvexMeasureExistsPred2 (s 0)) (i k) + τ k := by
  obtain ⟨core_arithmetic_le_lem_1694, hy1, ny⟩ := Set.not_subset.1 deriv_norm_integral_le_lem
  obtain ⟨𝓕, f1, f2⟩ := hW.1
  have x1 := (f2.le hy1).1
  have n0 := mul_ne_zero_iff.1 (h_step_hyp_55546 ▸ h0 core_arithmetic_le_lem_1694 x1 ny :)
  obtain ⟨h_step_hyp_2886, s0, s1⟩ := OptimalSubvarieties.MatrixLinearNs1428.complex_analytic_iff_lem_4 ((a.b.val_fld_5832 g r M c _ tac_step_4).off _ x1.1)
  obtain ⟨T, hT, h_step_hyp_1914, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := ComplexAnalyticNs6.coreArithmeticDef_100 hB.model x1.2 n0.2
  obtain ⟨U₁, ⟨h_le_hyp_8134, h_step_hyp_33844, hx₁⟩, mu, z₁⟩ := (OptimalSubvarieties.MatrixLinearNs1428.complex_analytic_eq_lem_298 a.G.f.val_fld_4024 a.l.val_fld_346 a.l.val_fld_1226 a.l.val_fld_5166 a.l.val_fld_3830 j.complex_analytic_mem_lem_50 a.b.val_fld_5832 a.b.val_fld_4704 OptimalSubvarieties.MatrixLinearNs1428.P.complex_analytic_eq_lem_702
    OptimalSubvarieties.MatrixLinearNs1428.mvpoly_poly_card_mem_lem_12 a.IsMatrixLinearLePred76 g r M c _ tac_step_4).2 _ s0 _ ((s1 _).2 n0.1)
  obtain ⟨a₂, ρ₂, MatrixLinearNs1262, WittSubspaceNs282, polynomial_rings_eq_lem_4404, h₁, h₂⟩ := polynomial_rings_exists_lem_22 G.c M
  obtain ⟨U₂, h_step_hyp_62650, h_step_hyp_7840, hx₂, -, cn, z₂, -⟩ := x.ub B.D G.c M a₂ ρ₂ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 κ θ 𝒯 hM hB T hT h_step_hyp_1914 s2 _ witt_subspace_eq_lem_2272
  have matrix_linear_le_lem_2040 : ∀ z, z ∈ absProdDef (B.X r) Θ (h_step_hyp_2886 ×ˢ h_step_hyp_1914) ↔ z.1 ∈ absProdDef (OptimalSubvarieties.absDef_574 g r) (OptimalSubvarieties.co M) h_step_hyp_2886 ∧ z.2 ∈ absProdDef B.D.X θ h_step_hyp_1914 := fun z => by
    simp only [absProdDef, Set.mem_setOf_eq, Finset.prod_ne_zero_iff, h_step_hyp_55546, artin_galois_exists_lem_240, Finset.mem_product, mul_ne_zero_iff]
    exact ⟨fun h => ⟨⟨h.1.1, fun k u => (h.2 (k, _) ⟨u, witt_subspace_eq_lem_2272⟩).1⟩, h.1.2, fun k u => (h.2 (_, k) ⟨(s1 _).2 n0.1, u⟩).2⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, fun k u => ⟨h.1.2 _ u.1, h.2.2 _ u.2⟩⟩⟩
  obtain ⟨V, polynomial_rings_le_lem_1078, hx, P₀, -, hP⟩ : ∃ V : ComplexAnalyticNs6.MatrixLinearNs1134 G.polynomial_rings_eq_lem_2166 _, (∀ v, v ∈ V.Ω ↔ v ∈ G.polynomial_rings_eq_lem_2166.X ∧ G.IsConvexMeasureExistsPred2 v ∈ absProdDef (B.X r) Θ (h_step_hyp_2886 ×ˢ h_step_hyp_1914)) ∧
      (∀ v, V.x v = Sum.elim (cardProdDef (OptimalSubvarieties.co M) c₀.1 h_step_hyp_2886 (G.IsConvexMeasureExistsPred2 v).1) (cardProdDef θ c₀.2 h_step_hyp_1914 (G.IsConvexMeasureExistsPred2 v).2)) ∧ ∃ P, ComplexAnalyticNs6.IsMvpolyPolyPrimeEqPred V P := by
    obtain ⟨v, m, rfl⟩ := polynomial_rings_exists_lem_266 G x1
    have m1 := h_step_hyp_33844.ge (show v ∘ .inl ∈ _ from ⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩)
    have log_sum_prod_exists_lem := h_step_hyp_7840.ge (show v ∘ .inr ∈ _ from ⟨m.2, witt_subspace_eq_lem_3180⟩)
    exact ⟨matrix_det_eq_lem mu h_le_hyp_8134 polynomial_rings_eq_lem_4404 h_step_hyp_62650, fun v => ⟨fun h => ⟨⟨mu.mem _ h.1, (h_step_hyp_7840.le h.2).1⟩, (matrix_linear_le_lem_2040 _).2 ⟨h_step_hyp_33844.le h.1, (h_step_hyp_7840.le h.2).2⟩⟩,
      fun h => ⟨h_step_hyp_33844.ge ((matrix_linear_le_lem_2040 _).1 h.2).1, h_step_hyp_7840.ge ⟨h.1.2, ((matrix_linear_le_lem_2040 _).1 h.2).2⟩⟩⟩, fun v => congrArg₂ Sum.elim (congrFun hx₁ _) (congrFun hx₂ _),
      (z₁ ⟨_, m1⟩).elim fun _ p => (z₂ ⟨_, log_sum_prod_exists_lem⟩).elim fun _ q => complex_analytic_exists_lem_16 mu h_le_hyp_8134 polynomial_rings_eq_lem_4404 h_step_hyp_62650 p q cn ⟨v, m1, log_sum_prod_exists_lem⟩⟩
  clear h_le_hyp_8134 h_step_hyp_33844 hx₁ mu z₁ h_step_hyp_62650 h_step_hyp_7840 hx₂ cn z₂ U₁ U₂ polynomial_rings_eq_lem_4404 h₁ h₂
  have e1 : ∀ v, linear_recurrence_le_lem Θ c₀ (G.IsConvexMeasureExistsPred2 v) = fun k => V.x v (.inl (some k.1)) * V.x v (.inr (some k.2)) := fun v => funext fun k => by
    rw [hx, h_step_hyp_55546]; exact (div_mul_div_comm _ _ _ _).symm
  let V' : ComplexAnalyticNs6.MatrixLinearNs1134 G.polynomial_rings_eq_lem_2166 (_ ⊕ _) := ⟨V.Γ, V.Ω, fun v => Sum.elim (V.x v) (linear_recurrence_le_lem Θ c₀ (G.IsConvexMeasureExistsPred2 v)), V.isOpen, V.schemes_curves_eq_lem_3268, fun γ c v m =>
    ⟨(V.schemes_curves_eq_lem_248 γ c v m).1, by simp only [e1, (V.schemes_curves_eq_lem_248 γ c v m).2]⟩, fun v m => polynomial_rings_eq_lem_1434 (V.matrix_linear_eq_lem_6810 v m) (by
      simp only [e1]; exact AnalyticAt.pi fun k => (analyticAt_pi_iff.1 (V.matrix_linear_eq_lem_6810 v m) _).mul (analyticAt_pi_iff.1 (V.matrix_linear_eq_lem_6810 v m) _)),
    fun v m => (V.core_arithmetic_eq_lem_19028 v m).elim fun f h => ⟨.inl ∘ f, h⟩, fun K c => (V.proper _ (c.image (contDef_18 .inl).continuous)).imp fun _ a =>
      ⟨a.1, a.2.1, fun v m k => a.2.2 v m ⟨_, k, rfl⟩⟩⟩
  have m0 : c₀ ∈ h_step_hyp_2886 ×ˢ h_step_hyp_1914 := Finset.mem_product.2 ⟨(s1 _).2 n0.1, witt_subspace_eq_lem_2272⟩
  have nz : ∀ v ∈ V.Ω, Θ (G.IsConvexMeasureExistsPred2 v) c₀ ≠ 0 := fun v m => Finset.prod_ne_zero_iff.1 ((polynomial_rings_le_lem_1078 v).1 m).2.2 _ m0
  have val_fld_2744 : ∀ v ∈ V.Ω, V'.x v ∈ zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.IsConvexMeasureExistsPred2 v ∈ W})) → G.IsConvexMeasureExistsPred2 v ∈ W := fun v m h =>
    f2.ge ⟨((polynomial_rings_le_lem_1078 v).1 m).2.1, fun f u => by
      obtain ⟨k, F, b, -, rfl⟩ := f1 u
      have e : ∀ v, aeval (V'.x v) (rename .inr F) = (Θ (G.IsConvexMeasureExistsPred2 v) c₀)⁻¹ ^ k * eval (Θ (G.IsConvexMeasureExistsPred2 v)) F := fun v =>
        (PureShimura.G.cont_eventually_lem_4 _ _ F).trans ((congrArg (eval · F) (PureShimura.G.matrix_linear_eq_lem_7162 _ _ _)).trans (PureShimura.G.hom b _ _))
      exact (mul_eq_zero.1 ((e v).symm.trans (h _ (Set.forall_mem_image.2 fun v' m' => (e v').trans
        (mul_eq_zero_of_right _ ((f2.le m'.2).2 _ u)))))).resolve_left (pow_ne_zero _ (inv_ne_zero (nz v m)))⟩
  have IsConvexMeasureExistsPred82 : zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.IsConvexMeasureExistsPred2 v ∈ W})) ⊆ V'.x '' V.Ω := fun z h => by
    obtain ⟨v, m, e⟩ := hP.le (show z ∘ .inl ∈ _ from fun p u => (aeval_rename _ _ _).symm.trans (h _
      (Set.forall_mem_image.2 fun v' m' => (aeval_rename _ _ _).trans (hP.ge ⟨_, m'.1, rfl⟩ p u))))
    refine ⟨v, m, funext fun o => o.rec (congrFun e) fun k => ?_⟩
    simpa [V', e1, e, sub_eq_zero] using h (.X (.inl (.inl (some k.1))) * .X (.inl (.inr (some k.2))) - .X (.inr k))
      (Set.forall_mem_image.2 fun _ _ => by simp [V', e1])
  obtain ⟨i, t1, t2, R, MatrixLinearNs1918, hR⟩ := ComplexAnalyticNs6.complex_analytic_eq_lem_886 a.G.f.val_fld_2068 a.G.f.val_fld_1576 a.G.f.val_fld_4112 ComplexAnalyticNs6.core_arithmetic_eq_lem_6542 mvpolyPolyDef_182 hW hW' m0
    ⟨hy1, (matrix_linear_le_lem_2040 _).2 ⟨⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩, witt_subspace_eq_lem_3180⟩⟩ ny
  generalize MatrixLinearNs2372.F.dim (B.X r) (polynomial_rings_iff_lem_218 Θ) W = d at i t1 t2 R MatrixLinearNs1918 hR ⊢
  have matrix_linear_le_lem_2088 : ∀ o, ComplexAnalyticNs22 {v ∈ V.Ω | G.IsConvexMeasureExistsPred2 v ∈ W} (fun v => linear_recurrence_le_lem Θ c₀ (G.IsConvexMeasureExistsPred2 v) ∘ i) (V'.x · o) := by
    have t := fun k φ (e : ∀ v ∈ V.Ω, linear_recurrence_le_lem Θ c₀ (G.IsConvexMeasureExistsPred2 v) k = φ v) => (show ComplexAnalyticNs22 {v ∈ V.Ω | G.IsConvexMeasureExistsPred2 v ∈ W} (fun v => linear_recurrence_le_lem Θ c₀ (G.IsConvexMeasureExistsPred2 v) ∘ i) φ from
      (t2 (some k)).imp fun _ h => ⟨h.1, fun v m => e v m.1 ▸ h.2 _ ⟨m.2, ((polynomial_rings_le_lem_1078 v).1 m.1).2⟩⟩)
    simp only [V', hx]
    subst h_step_hyp_55546
    rintro ((o | o) | k)
    exacts [polynomial_rings_prop_of_prod_lem_14 (θ := fun v => OptimalSubvarieties.co M (G.IsConvexMeasureExistsPred2 v).1) ((s1 _).2 n0.1) (fun k => t (k, c₀.2) _ fun v m =>
      mul_div_mul_right _ _ (right_ne_zero_of_mul (nz v m))) (fun v m => ((matrix_linear_le_lem_2040 _).1 ((polynomial_rings_le_lem_1078 v).1 m.1).2).1.2) o,
      polynomial_rings_prop_of_prod_lem_14 (θ := fun v => θ (G.IsConvexMeasureExistsPred2 v).2) witt_subspace_eq_lem_2272 (fun k => t (c₀.1, k) _ fun v m => mul_div_mul_left _ _ (left_ne_zero_of_mul (nz v m)))
        (fun v m => ((matrix_linear_le_lem_2040 _).1 ((polynomial_rings_le_lem_1078 v).1 m.1).2).2.2) o, t k _ fun _ _ => rfl]
  obtain ⟨polynomial_rings_lt_lem_158, σ, b⟩ := ComplexAnalyticNs6.complex_analytic_eventually_of_mvpoly_poly_lem ComplexAnalyticNs6.core_arithmetic_eq_lem_2048 ComplexAnalyticNs6.core_arithmetic_eq_lem_23034 ComplexAnalyticNs6.core_arithmetic_eq_lem_22606 V' IsConvexMeasureExistsPred82 (.inr ∘ i) (fun R h => t1 R fun z u => by
    obtain ⟨v, m, rfl⟩ := polynomial_rings_exists_lem_266 G u.2.1
    exact h (V'.x v) fun p q => q _ ⟨v, ⟨(polynomial_rings_le_lem_1078 v).2 ⟨m, u.2⟩, u.1⟩, rfl⟩) fun o => (matrix_linear_le_lem_2088 o).imp fun _ h => ⟨h.1, fun z u => by
      obtain ⟨v, m, rfl⟩ := IsConvexMeasureExistsPred82 u
      exact h.2 v ⟨m, val_fld_2744 v m u⟩⟩
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, b⟩ := Metric.eventually_nhds_iff_ball.1 b
  have mvpoly_poly_eq_lem_1986 := fun w u => (polynomial_rings_le_lem_1078 _).1 (b w u).2.1
  have polynomial_rings_eq_lem_4406 := fun w u => val_fld_2744 _ (b w u).2.1 (b w u).2.2.1
  have tr := fun p : OptimalSubvarieties.artin_galois_eq_lem_4852 g r M × B.D.core_arithmetic_eq_of_matrix_lem_476 M => ((poly_exists_lem_24 g r B).1 p.1 (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l p.1.2) p.2 (core_arithmetic_le_lem_6248 x.lv _ h3 p.2.2)).elim
    fun _ h => (h.2.2.2 l).imp fun _ h => h.2.2.2 y matrix_linear_prop_lem_2132
  obtain ⟨_, ⟨p, rfl⟩, c⟩ := core_arithmetic_le_lem_1308 g r B _ (ball polynomial_rings_lt_lem_158 ρ) (fun w => G.IsConvexMeasureExistsPred2 (σ w)) (Set.range fun p : OptimalSubvarieties.artin_galois_eq_lem_4852 g r M × B.D.core_arithmetic_eq_of_matrix_lem_476 M =>
    matrix_linear_eq_lem_120 p.1.1 p.2.1 '' submoduleAbsDef l y) isOpen_ball ((convex_ball _ _).isConnected ⟨_, mem_ball_self IsCoreArithmeticExistsPred468⟩)
    (fun w u => (polynomial_rings_eq_lem_4658 G (mvpoly_poly_eq_lem_1986 w u).1).comp (b w u).1) (Set.image_subset_iff.2 fun w u => (mvpoly_poly_eq_lem_1986 w u).2.1) (Set.countable_range _)
    (Set.forall_mem_range.2 fun p => (tr p).imp fun _ h => ⟨_, h.1, h.2.2.1⟩) ⟨polynomial_rings_lt_lem_158, mem_ball_self IsCoreArithmeticExistsPred468, mem_of_superset (ball_mem_nhds _ IsCoreArithmeticExistsPred468)
      fun w u => (polynomial_rings_iff_lem_290 (polynomial_rings_eq_lem_4406 w u)).elim fun γ ⟨c1, δ, c2, z, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ => ⟨_, ⟨(⟨γ, c1⟩, ⟨δ, c2⟩), rfl⟩, z, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634.symm⟩⟩
  obtain ⟨l', c1, -, c2, matrix_linear_eq_lem_12938, -⟩ := tr p
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := _root_.mem_closure_iff.1 (PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.abs_ne_zero_lem_106 MatrixLinearNs1918 polynomial_rings_lt_lem_158) _ isOpen_ball (mem_ball_self IsCoreArithmeticExistsPred468)
  refine ⟨l', _, c1, matrix_linear_eq_lem_12938, c2.ge.trans (Set.image_subset_iff.2 fun z u => ⟨_, p.1.2, _, p.2.2, z, u, rfl⟩), i, fun τ => σ (w + τ),
    AnalyticAt.comp_of_eq (f := (w + ·)) (b w abelianHeightsDef_260).1 (analyticAt_const.add analyticAt_id) (add_zero w), ?_⟩
  simp only [add_zero]
  exact ⟨fun k => complexAnalyticDef_38 ((congrArg (eval · R) (b w abelianHeightsDef_260).2.2.2.symm).trans (hR _ ⟨polynomial_rings_eq_lem_4406 w abelianHeightsDef_260, (mvpoly_poly_eq_lem_1986 w abelianHeightsDef_260).2⟩ k)),
    (((continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually (isOpen_ball.mem_nhds abelianHeightsDef_260)).mono fun τ u =>
      ⟨⟨(mvpoly_poly_eq_lem_1986 _ u).1, polynomial_rings_eq_lem_4406 _ u, c2.le (c ⟨_, u, rfl⟩)⟩, fun k => (congrFun (b _ u).2.2.2 k).trans
        (congrArg (· + τ k) (congrFun (b w abelianHeightsDef_260).2.2.2 k).symm)⟩⟩
end MixedShimura.G
