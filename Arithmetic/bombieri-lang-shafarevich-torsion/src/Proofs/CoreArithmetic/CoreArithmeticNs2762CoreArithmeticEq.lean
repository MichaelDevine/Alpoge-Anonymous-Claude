import Proofs.ConvexMeasure.CoreArithmeticNs3214ComplexAnalyticNs64

noncomputable section
open Filter Topology Complex
open scoped ContDiff
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs2762
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ConvexMeasureNs1070 n V} {Z : MatrixLinearNs2890 n} {K : ArtinGaloisNs80 G Z}
  {X Y : K.S →L[ℂ] K.S} {a b : Z.M → V →L[ℂ] V}

theorem core_arithmetic_eq_lem_24988 (h : ∃ X, K.IsCoreArithmeticPropPred12 X a) : K.IsCoreArithmeticPropPred12 (K.polynomial_rings_le_of_nat_deg_lem a) a := by
  rw [ArtinGaloisNs80.polynomial_rings_le_of_nat_deg_lem, dif_pos h]
  exact h.choose_spec
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (h : K.IsCoreArithmeticPropPred12 X a) (h' : K.IsCoreArithmeticPropPred12 Y a) : X = Y :=
  ContinuousLinearMap.ext fun s => K.inj (funext fun x => (h s x).trans (h' s x).symm)
theorem add (h : K.IsCoreArithmeticPropPred12 X a) (h' : K.IsCoreArithmeticPropPred12 Y b) : K.IsCoreArithmeticPropPred12 (X + Y) (a + b) := fun s x => by simp [h s x, h' s x]
theorem core_arithmetic_prop_lem_12 (h : K.IsCoreArithmeticPropPred12 X a) (h' : K.IsCoreArithmeticPropPred12 Y b) : K.IsCoreArithmeticPropPred12 (X - Y) (a - b) := fun s x => by simp [h s x, h' s x]
theorem smul (c : ℂ) (h : K.IsCoreArithmeticPropPred12 X a) : K.IsCoreArithmeticPropPred12 (c • X) (c • a) := fun s x => by simp [h s x]
theorem mul (h : K.IsCoreArithmeticPropPred12 X a) (h' : K.IsCoreArithmeticPropPred12 Y b) : K.IsCoreArithmeticPropPred12 (X * Y) (a * b) := fun s x =>
  (h (Y s) x).trans (congrArg (a x) (h' s x))
theorem IsAbelianHeightsLePred24 (c : ℂ) : K.IsCoreArithmeticPropPred12 (algebraMap ℂ _ c) (c • 1) := fun s x => by simp [Algebra.algebraMap_eq_smul_one]
theorem mvpoly_poly_supp_le_lem_98 (f : Polynomial ℂ) (h : K.IsCoreArithmeticPropPred12 X a) : K.IsCoreArithmeticPropPred12 (Polynomial.aeval X f) fun x => Polynomial.aeval (a x) f := by
  induction f using Polynomial.induction_on with
  | C c => exact fun s x => by simp [Algebra.algebraMap_eq_smul_one]
  | add p q u v => simp only [map_add]; exact add u v
  | monomial k c u => simp only [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, Polynomial.aeval_X]; exact mul u h
theorem IsAbsPropPred6 (h : K.IsCoreArithmeticPropPred12 X a) : K.IsCoreArithmeticPropPred12 (sumDef_8 n X) fun x => sumDef_8 n (a x) := by
  simpa only [map_sum, map_smul, sumDef_8, card_abs_prod_le_lem] using mvpoly_poly_supp_le_lem_98 (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • Lagrange.basis (Finset.range (n + 1)) (coreArithmeticDef_22 n) k) h

theorem mk (h : ∀ s, IsConvexMeasureEventuallyPred26 (G.rep fun x => a x (K.ι s x))) {ε : ℝ} (k : ∀ s s', (K.ι s' = fun x => a x (K.ι s x)) → ‖s'‖ ≤ ε * ‖s‖) : ∃ X, K.IsCoreArithmeticPropPred12 X a := by
  choose f e using fun s => (K.range _).2 (h s)
  exact ⟨LinearMap.mkContinuous ⟨⟨f, fun s t => K.inj (funext fun x => by simp [e])⟩, fun c s => K.inj (funext fun x => by simp [e])⟩ ε fun s => k s _ (e s),
    fun s => congrFun (e s)⟩

theorem matrix_linear_exists_lem_198 {M ι : Type} [TopologicalSpace M] [CompactSpace M] {f g : ι → M → ℝ} (matrixLinearDef_936 : ∀ u x, 0 ≤ g u x)
    (h : ∀ x₀, ∃ ε, ∀ᶠ x in 𝓝 x₀, ∀ u, f u x ≤ ε * g u x) : ∃ ε ≥ (0 : ℝ), ∀ u x, f u x ≤ ε * g u x := by
  choose ε h using h
  obtain ⟨t, e⟩ := finite_cover_nhds h
  refine ⟨∑ x ∈ t, |ε x|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun u x => ?_⟩
  obtain ⟨y, m, k⟩ := Set.mem_iUnion₂.1 (e.ge (Set.mem_univ x))
  exact (k u).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (f := fun x => |ε x|) (fun _ _ => abs_nonneg _) m)) (matrixLinearDef_936 u x))

theorem ev {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : ComplexAnalyticNs64 n Z.M → E n → F} (R' : ComplexAnalyticNs64 n Z.M → E n → F) (hs : ∀ x : Z.M, IsDetLtPred (chartAt (E n) x))
    (h : ∀ c, IsDetLtPred c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (R' c) y ∧ R c y = R' c y) (x : Z.M) : ∃ c, IsDetLtPred c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (R c) (c x) :=
  ⟨_, hs x, mem_chart_source _ x, (h _ (hs x) _ (mem_chart_target _ x)).1.congr_of_eventuallyEq
    (mem_of_superset (chart_target_mem_nhds _ x) fun y m => (h _ (hs x) y m).2)⟩

theorem matrix_linear_exists_lem_20 {A : E n → V →L[ℂ] V} {f : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ A y) (k : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun y => A y (f y)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y (h.prodMk k)
theorem matrix_det_eq_zero_lem_2 {A B : E n → V →L[ℂ] V} {y : E n} (h : ContDiffAt ℝ ∞ A y) (k : ContDiffAt ℝ ∞ B y) : ContDiffAt ℝ ∞ (fun y => A y * B y) y := h.mul k
theorem core_arithmetic_eq_lem_13084 (c : ComplexAnalyticNs64 n Z.M) (y : E n) : G.convexMeasureDef_672 (a + b) c y = G.convexMeasureDef_672 a c y + G.convexMeasureDef_672 b c y := by simp only [ConvexMeasureNs1070.convexMeasureDef_672, Pi.add_apply, mul_add, add_mul]
theorem diff_eq_lem_124 (r : ℂ) (c : ComplexAnalyticNs64 n Z.M) (y : E n) : G.convexMeasureDef_672 (r • a) c y = r • G.convexMeasureDef_672 a c y := by simp only [ConvexMeasureNs1070.convexMeasureDef_672, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]

theorem polynomial_rings_dvd_of_mvpoly_poly_lem (w : ∀ j, ConvexMeasureNs1494 G.N (G.a j) 1 ∧ ConvexMeasureNs1494 G.N (G.b j) (-1)) {f g : E n → V} {y : E n} (h : DifferentiableAt ℝ f y) (e : g =ᶠ[𝓝 y] fun z => G.N (f z)) :
    G.N (G.IsConvexMeasureEqPred148 f y) - G.IsConvexMeasureEqPred148 g y = G.sumDef_238 f y - G.matrixLinearDef_544 f y := by
  have d : ∀ v, fderiv ℝ g y v = G.N (fderiv ℝ f y v) := fun v =>
    DFunLike.congr_fun (e.fderiv_eq.trans ((G.N.restrictScalars ℝ).hasFDerivAt.comp y h.hasFDerivAt).fderiv) v
  have z : ∀ j, core_arithmetic_eq_zero_lem_70 j g y = G.N (core_arithmetic_eq_zero_lem_70 j f y) ∧ polynomialRingsDef_2 j g y = G.N (polynomialRingsDef_2 j f y) := fun j => by simp [core_arithmetic_eq_zero_lem_70, polynomialRingsDef_2, d]
  have u : ∀ j v, G.N (G.a j v) = G.a j v + G.a j (G.N v) ∧ G.N (G.b j v) = -G.b j v + G.b j (G.N v) := fun j v =>
    ⟨eq_add_of_sub_eq ((DFunLike.congr_fun (w j).1 v).trans (one_smul _ _)), eq_add_of_sub_eq ((DFunLike.congr_fun (w j).2 v).trans (neg_one_smul ℂ (G.b j v)))⟩
  simp only [ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.sumDef_238, ConvexMeasureNs1070.matrixLinearDef_544, map_add, map_sum, z, u, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

theorem det_eq_lem_278 (c : ComplexAnalyticNs64 n Z.M) (s : K.S) (y : E n) {p q : V} (h : G.rep (K.ι (K.d s)) c y = p + q)
    (k : G.rep (K.ι (K.P.N (K.d s))) c y - G.rep (K.ι (K.d (K.P.N s))) c y = p - q) : G.rep (K.ι (K.P.IsPolynomialRingsExistsPred102 s)) c y = q ∧ G.rep (K.ι (K.P.derivDef_8 s)) c y = p := by
  have e1 : K.P.IsPolynomialRingsExistsPred102 s = (1 / 2 : ℂ) • (K.d s - (K.P.N (K.d s) - K.d (K.P.N s))) := rfl
  have e2 : K.P.derivDef_8 s = (1 / 2 : ℂ) • (K.d s + (K.P.N (K.d s) - K.d (K.P.N s))) := rfl
  simp only [e1, e2, ConvexMeasureNs1070.rep, map_smul, map_sub, map_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply] at h k ⊢
  rw [h, k]
  constructor <;> module

end ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs2762
