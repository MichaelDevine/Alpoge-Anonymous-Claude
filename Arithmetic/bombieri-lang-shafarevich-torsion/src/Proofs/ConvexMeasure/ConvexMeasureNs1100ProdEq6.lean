import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214.ConvexMeasureNs1100
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ConvexMeasureNs1070 n V} {Z : MatrixLinearNs2890 n}
  {A A' : Set (E n)} {χ : E n → ℝ} {α β : E n → V →L[ℂ] V} {f f' : E n → V} {c : ComplexAnalyticNs64 n Z.M} {F F₁ F₂ : (E n → V) → E n → V}

abbrev prod_eq_lem_6 (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => χ y • 1
def matrixLinearDef_510 (G : ConvexMeasureNs1070 n V) (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => G.e (fderiv ℝ (fun z => (χ z : ℂ)) y)
def PolynomialRingsChainNs4 (F : (E n → V) → E n → V) : Prop := ∀ A f, ConvexMeasureNs42 A f → (∃ A', ConvexMeasureNs42 A' (F f)) ∧
  ∀ A' f' (a : ℂ), ConvexMeasureNs42 A' f' → F (a • f + f') = a • F f + F f'

theorem diff_deriv_eq_lem_8 {M : ℝ} (h : IsConvexMeasureExistsPred112 F M) : PolynomialRingsChainNs4 F := fun A f hf => ⟨(h A f hf).1, (h A f hf).2.2⟩
theorem convex_measure_eq_lem_7090 (h : ConvexMeasureNs42 A χ) : ConvexMeasureNs42 A (prod_eq_lem_6 V χ) :=
  ⟨h.1, h.2.1.smul contDiff_const, fun y hy => by simp only [prod_eq_lem_6, h.2.2 y hy, zero_smul]⟩
theorem artinGaloisDef_132 (h : ConvexMeasureNs42 A χ) : ContDiff ℝ ∞ fun z => (χ z : ℂ) := ofRealCLM.contDiff.comp h.2.1
theorem deriv_eq_lem_568 (h : ConvexMeasureNs42 A χ) : ConvexMeasureNs42 A (matrixLinearDef_510 G χ) := by
  refine ⟨h.1, (G.e.restrictScalars ℝ).contDiff.comp (contDiff_infty_iff_fderiv.1 (artinGaloisDef_132 h)).2, fun y hy => ?_⟩
  have : (fun z => (χ z : ℂ)) =ᶠ[𝓝 y] fun _ => 0 :=
    Filter.mem_of_superset (h.1.isClosed.isOpen_compl.mem_nhds hy) fun z hz => by simp [h.2.2 z hz]
  simp only [matrixLinearDef_510, this.fderiv_eq, fderiv_fun_const, Pi.zero_apply, map_zero]
theorem cont_eq_lem_96 (h : ContDiff ℝ ∞ α) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun y => α y (f y) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp h).clm_apply hf
theorem cont_eq_lem_34 (h : ConvexMeasureNs42 A α) (hf : ContDiff ℝ ∞ f) : ConvexMeasureNs42 A fun y => α y (f y) :=
  ⟨h.1, cont_eq_lem_96 h.2.1 hf, fun y hy => by simp only [h.2.2 y hy, ContinuousLinearMap.zero_apply]⟩
theorem cont_eq_lem_374 (h : ContDiff ℝ ∞ α) (h' : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ fun y => α y * β y :=
  (((ContinuousLinearMap.compL ℂ V V V).bilinearRestrictScalars ℝ).contDiff.comp h).clm_apply h'
theorem convex_measure_eq_lem_5462 (h : ConvexMeasureNs42 A α) (h' : ContDiff ℝ ∞ β) : (ConvexMeasureNs42 A fun y => α y * β y) ∧ ConvexMeasureNs42 A fun y => β y * α y :=
  ⟨⟨h.1, cont_eq_lem_374 h.2.1 h', fun y hy => by simp only [h.2.2 y hy, zero_mul]⟩,
    h.1, cont_eq_lem_374 h' h.2.1, fun y hy => by simp only [h.2.2 y hy, mul_zero]⟩
theorem convex_measure_eq_lem_6460 (h : ConvexMeasureNs42 A f) (h' : ConvexMeasureNs42 A' f') : ConvexMeasureNs42 (A ∪ A') fun y => f y - f' y :=
  ⟨h.1.union h'.1, h.2.1.sub h'.2.1, fun y hy => by
    simp only [h.2.2 y fun q => hy (Or.inl q), h'.2.2 y fun q => hy (Or.inr q), sub_zero]⟩
theorem core_arithmetic_eq_lem_17080 (h : ConvexMeasureNs42 A f) (h' : ConvexMeasureNs42 A' f') (a : ℂ) : G.IsConvexMeasureEqPred148 (a • f + f') = a • G.IsConvexMeasureEqPred148 f + G.IsConvexMeasureEqPred148 f' := by
  funext y
  have e : fderiv ℝ (a • f + f') y = a • fderiv ℝ f y + fderiv ℝ f' y :=
    (((h.2.1.differentiable (by simp) y).hasFDerivAt.const_smul a).add (h'.2.1.differentiable (by simp) y).hasFDerivAt).fderiv
  have hz : ∀ j, core_arithmetic_eq_zero_lem_70 j (a • f + f') y = a • core_arithmetic_eq_zero_lem_70 j f y + core_arithmetic_eq_zero_lem_70 j f' y := fun j => by
    simp only [core_arithmetic_eq_zero_lem_70, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  have hb : ∀ j, polynomialRingsDef_2 j (a • f + f') y = a • polynomialRingsDef_2 j f y + polynomialRingsDef_2 j f' y := fun j => by
    simp only [polynomialRingsDef_2, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  simp only [ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.sumDef_238, ConvexMeasureNs1070.matrixLinearDef_544, hz, hb, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    Pi.add_apply, Pi.smul_apply, smul_add]
  abel
theorem convex_measure_mem_lem_96 (f f' : E n → V) : G.ext c (fun y => f y + f' y) = G.ext c f + G.ext c f' := by
  funext x
  by_cases h : x ∈ c.source
  · simp only [ConvexMeasureNs1070.ext, Pi.add_apply, Set.indicator_of_mem h, map_add]
  · simp only [ConvexMeasureNs1070.ext, Pi.add_apply, Set.indicator_of_notMem h, add_zero]
theorem convex_measure_eq_lem_7030 {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ (fun z => β z (G.rep u c z)) + F₂ fun z => β z (G.rep u c z)) :
    core_arithmetic_eq_of_matrix_lem_232 G c α F β u = core_arithmetic_eq_of_matrix_lem_232 G c α F₁ β u + core_arithmetic_eq_of_matrix_lem_232 G c α F₂ β u := by
  unfold core_arithmetic_eq_of_matrix_lem_232
  rw [h, ← convex_measure_mem_lem_96]
  simp only [Pi.add_apply, map_add]
theorem convex_measure_eq_lem_5434 {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ fun z => β z (G.rep u c z)) :
    core_arithmetic_eq_of_matrix_lem_232 G c α F β u = core_arithmetic_eq_of_matrix_lem_232 G c α F₁ β u := by
  unfold core_arithmetic_eq_of_matrix_lem_232
  rw [h]
theorem expDef_4 (k : ℕ) : (1 / ((k : ℝ) + 1)) > 0 := by positivity
theorem sqrt_abs_le_lem_16 {a C : ℝ} (h : a ≤ C * sqrtNormIntegralDef f) : a ≤ |C| * sqrtNormIntegralDef f := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))

variable [FiniteDimensional ℂ V] (H : PolynomialRingsNs32) (K : ArtinGaloisNs80 G Z)
include H

theorem convex_measure_eq_lem_4924 (h : ConvexMeasureNs42 A f) : ConvexMeasureNs42 A (G.IsConvexMeasureEqPred148 f) := by
  obtain ⟨κ, hκ⟩ := H.ArtinGaloisNs896.1 n
  obtain ⟨C, h5⟩ := H.ArtinGaloisNs896.2 n V G κ hκ
  exact (h5 1 one_pos A f h).2.2.2.2.1
theorem abs_eq_lem_1352 {C : ℝ} (hF : PolynomialRingsChainNs4 F) (h : ∀ A f, ConvexMeasureNs42 A f → sqrtNormIntegralDef (G.IsConvexMeasureEqPred148 (F f)) ≤ C * sqrtNormIntegralDef f) : IsConvexMeasureExistsPred112 (fun f => G.IsConvexMeasureEqPred148 (F f)) |C| := by
  intro A f hf
  obtain ⟨⟨B, hB⟩, e⟩ := hF A f hf
  refine ⟨⟨B, convex_measure_eq_lem_4924 H hB⟩, sqrt_abs_le_lem_16 (h A f hf), fun A' f' a hf' => ?_⟩
  obtain ⟨⟨B', hB'⟩, -⟩ := hF A' f' hf'
  change G.IsConvexMeasureEqPred148 (F (a • f + f')) = a • G.IsConvexMeasureEqPred148 (F f) + G.IsConvexMeasureEqPred148 (F f')
  rw [e A' f' a hf', core_arithmetic_eq_lem_17080 hB hB']
theorem convex_measure_eq_lem_782 (G : ConvexMeasureNs1070 n V) {κ : E n → ℝ} (hκ : ConvexMeasureNs466 κ) {ε : ℝ} (hε : ε > 0) : IsConvexMeasureExistsPred112 (integralDef_4 κ ε : (E n → V) → E n → V) 1 := by
  obtain ⟨C, h5⟩ := H.ArtinGaloisNs896.2 n V G κ hκ
  intro A f hf
  have := h5 ε hε A f hf
  exact ⟨⟨_, this.1⟩, by rw [one_mul]; exact this.2.2.1, fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').1⟩
theorem convex_measure_eq_lem_2964 (h : ConvexMeasureNs42 A χ) {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    G.IsConvexMeasureEqPred148 (fun z => prod_eq_lem_6 V χ z (f z)) y = prod_eq_lem_6 V χ y (G.IsConvexMeasureEqPred148 f y) + matrixLinearDef_510 G χ y (f y) :=
  ((H.CoreArithmeticNs3744 n V G f y hf).2.2.2.2.2.2.2.2.2.1 _ (artinGaloisDef_132 h).contDiffAt).1
theorem convex_measure_eq_lem_7362 (matrix_linear_le_lem_2338 : IsDetLtPred c) (s : K.S) {y : E n} (hy : y ∈ c.target) :
    ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.IsConvexMeasureEqPred148 (G.rep (K.ι s) c) y := by
  rw [K.d_eq]
  exact ((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c matrix_linear_le_lem_2338 y hy
theorem cont_subset_lem (matrix_linear_le_lem_2338 : IsDetLtPred c) (sub : A ⊆ c.target) (h : ConvexMeasureNs42 A β) (s : K.S) : ConvexMeasureNs42 A fun z => β z (G.rep (K.ι s) c z) :=
  (H.CoreArithmeticNs3312.2 n V A c.target (G.rep (K.ι s) c) h.1 c.open_target sub fun _ hy => (convex_measure_eq_lem_7362 H K matrix_linear_le_lem_2338 s hy).1.contDiffWithinAt).2
    (V →L[ℂ] V) V (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ) β h
theorem convex_measure_eq_lem_1108 (matrix_linear_le_lem_2338 : IsDetLtPred c) (sub : A ⊆ c.target) (h : ConvexMeasureNs42 A χ) (hβ : ConvexMeasureNs42 A β) (hF : PolynomialRingsChainNs4 F) {s w : K.S}
    (e : K.ι w = core_arithmetic_eq_of_matrix_lem_232 G c (prod_eq_lem_6 V χ) F β (K.ι s)) :
    K.ι (K.d w) = core_arithmetic_eq_of_matrix_lem_232 G c (prod_eq_lem_6 V χ) (fun f => G.IsConvexMeasureEqPred148 (F f)) β (K.ι s) + core_arithmetic_eq_of_matrix_lem_232 G c (matrixLinearDef_510 G χ) F β (K.ι s) := by
  obtain ⟨⟨B, hB⟩, -⟩ := hF _ _ (cont_subset_lem H K matrix_linear_le_lem_2338 sub hβ s)
  rw [K.d_eq, e]
  unfold core_arithmetic_eq_of_matrix_lem_232
  rw [((H.D2 n V G Z).2.2.2 c A _ matrix_linear_le_lem_2338 sub (cont_eq_lem_34 (convex_measure_eq_lem_7090 h) hB.2.1)).2.2, ← convex_measure_mem_lem_96]
  exact congrArg _ (funext fun y => convex_measure_eq_lem_2964 H h hB.2.1.contDiffAt)
theorem convex_measure_eq_lem_7000 (matrix_linear_le_lem_2338 : IsDetLtPred c) (sub : A ⊆ c.target) (h : ConvexMeasureNs42 A χ) (hF : PolynomialRingsChainNs4 F) (s : K.S) :
    core_arithmetic_eq_of_matrix_lem_232 G c α (fun f => F (G.IsConvexMeasureEqPred148 f)) (prod_eq_lem_6 V χ) (K.ι s) = core_arithmetic_eq_of_matrix_lem_232 G c α F (prod_eq_lem_6 V χ) (K.ι (K.d s)) + core_arithmetic_eq_of_matrix_lem_232 G c α F (matrixLinearDef_510 G χ) (K.ι s) := by
  have t0 := cont_subset_lem H K matrix_linear_le_lem_2338 sub (convex_measure_eq_lem_7090 h) s
  have t1 := cont_subset_lem H K matrix_linear_le_lem_2338 sub (convex_measure_eq_lem_7090 h) (K.d s)
  have t2 := cont_subset_lem H K matrix_linear_le_lem_2338 sub (deriv_eq_lem_568 (G := G) h) s
  have e : (G.IsConvexMeasureEqPred148 fun z => prod_eq_lem_6 V χ z (G.rep (K.ι s) c z)) =
      (1 : ℂ) • (fun z => prod_eq_lem_6 V χ z (G.rep (K.ι (K.d s)) c z)) + fun z => matrixLinearDef_510 G χ z (G.rep (K.ι s) c z) := by
    rw [one_smul]
    funext y
    by_cases hy : y ∈ A
    · have r := convex_measure_eq_lem_7362 H K matrix_linear_le_lem_2338 s (sub hy)
      rw [convex_measure_eq_lem_2964 H h r.1, ← r.2]
      rfl
    · rw [(convex_measure_eq_lem_4924 H t0).2.2 y hy]
      exact ((congrArg₂ (· + ·) (t1.2.2 y hy) (t2.2.2 y hy)).trans (add_zero 0)).symm
  unfold core_arithmetic_eq_of_matrix_lem_232
  rw [← convex_measure_mem_lem_96]
  refine congrArg _ (funext fun y => ?_)
  change α y (F (G.IsConvexMeasureEqPred148 fun z => prod_eq_lem_6 V χ z (G.rep (K.ι s) c z)) y) = _
  rw [e, (hF _ _ t1).2 _ _ 1 t2, one_smul, Pi.add_apply, map_add]
omit H [FiniteDimensional ℂ V] in
theorem sum_eq_lem_1426 {m : ℕ} {c : Fin m → ComplexAnalyticNs64 n Z.M} {χ : Fin m → E n → ℝ} {κ : E n → ℝ} {J : ℕ → K.S →L[ℂ] K.S} (matrix_eq_zero_lem_168 : IsConvexMeasurePropPred26 K c χ κ J) {k : ℕ}
    {X : Fin m → K.S →L[ℂ] K.S} (e : ∀ l s, K.ι (X l s) = core_arithmetic_eq_of_matrix_lem_232 G (c l) (prod_eq_lem_6 V (χ l)) (integralDef_4 κ (1 / ((k : ℝ) + 1))) (prod_eq_lem_6 V (χ l)) (K.ι s))
    (s : K.S) : J k s = ∑ l, X l s := K.inj (by
  rw [matrix_eq_zero_lem_168, map_sum]
  exact Finset.sum_congr rfl fun l _ => (e l s).symm)

end ProjectiveVarieties.CoreArithmeticNs3214.ConvexMeasureNs1100
