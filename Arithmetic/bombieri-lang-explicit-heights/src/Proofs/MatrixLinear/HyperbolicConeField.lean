import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1258MatrixDetDeriv
import Proofs.MatrixLinear.MatrixLinearNs914WittSubspace430
import Proofs.MatrixLinear.MatrixLinearNs2784Matrix190

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic

open ConvexMeasureNs1032.MatrixLinearNs842.PolynomialRingsNs1258 ConvexMeasureNs1032.MatrixLinearNs842.MatrixLinearNs914
  ConvexMeasureNs1032.MatrixLinearNs842.MatrixLinearNs2784 MvPolynomial

variable {N n R : ℕ}

private def field (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : Space2 N) : Space2 N :=
  fun l => eval y (σ i l)

private def mvpolyPolyCardDef_6 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin N)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin N)).symm m b)).det

private lemma matrix_linear_eq_of_mvpoly_poly_lem_26 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : Space2 N) : (fun m => eval y (mvpolyPolyCardDef_6 σ μ m)) = wittSubspaceDef_430 (fun a => field σ (μ a) y) := by
  funext m
  simp only [mvpolyPolyCardDef_6, wittSubspaceDef_430, mvpolyPolyMvpolyDef, field]
  rw [RingHom.map_det]
  rfl

private def mvpolyPolyMatrixDef_8 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : Space2 N) : ℝ :=
  matrixNormDef (wittSubspaceDef_430 fun a => field σ (μ a) y) (matrixDetDerivDef (mvpolyPolyCardDef_6 σ μ) y *ᵥ W)

private def matrixMvpolyPolyDef_4 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y : Space2 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (matrixDetDerivDef (mvpolyPolyCardDef_6 σ μ) y * matrixDef_190 (fun a => field σ (μ a) y))ᴴ *
    matrixDef_854 (wittSubspaceDef_430 fun a => field σ (μ a) y) *
      (matrixDetDerivDef (mvpolyPolyCardDef_6 σ μ) y * matrixDef_190 (fun a => field σ (μ a) y))

private lemma matrix_linear_eq_of_mvpoly_poly_lem_472 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y V : Space2 N) : star V ⬝ᵥ matrixMvpolyPolyDef_4 σ μ y *ᵥ V =
      (mvpolyPolyMatrixDef_8 σ μ y (matrixDef_190 (fun a => field σ (μ a) y) *ᵥ V) : ℂ) := by
  rw [matrixMvpolyPolyDef_4, matrix_linear_eq_of_matrix_lem_836, matrix_linear_eq_lem_7448, mvpolyPolyMatrixDef_8,
    ← mulVec_mulVec]

private lemma norm_eq_lem_150 (y V : Space2 N) (a : ℂ) : matrixNormDef y (a • V) = ‖a‖ ^ 2 * matrixNormDef y V := by
  simp only [matrixNormDef, matrixNormSumDef, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma norm_eq_of_mvpoly_poly_lem_4 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : Space2 N) (a : ℂ) : mvpolyPolyMatrixDef_8 σ μ y (a • W) = ‖a‖ ^ 2 * mvpolyPolyMatrixDef_8 σ μ y W := by
  rw [mvpolyPolyMatrixDef_8, mulVec_smul, norm_eq_lem_150, mvpolyPolyMatrixDef_8]

private lemma matrix_linear_prop_lem_478 {C : Cone N n} {y V : Space2 N} (h : C.ConvexMeasureConeNs6 y V) (a : ℂ) :
    C.ConvexMeasureConeNs6 y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ ν : Fin (n + 1) → Fin R}

private lemma matrix_linear_prop_of_submodule_lem_90 (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (i : Fin R) : C.ConvexMeasureConeNs6 y (field σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma submodule_iff_of_lin_indep_lem_2 (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (W : Space2 N) :
    W ∈ Submodule.span ℂ (Set.range fun a => field σ (μ a) y) ↔ C.ConvexMeasureConeNs6 y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => matrix_linear_prop_of_submodule_lem_90 hs hy _, hμ⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨μ a, rfl⟩

private lemma lin_indep_eq_of_submodule_lem (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) : ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := by
  obtain ⟨-, ⟨V, hV⟩, h_eq_hyp_8408, -⟩ := (hC N n C).2.2 y hy
  have mvpoly_poly_submodule_exists_lem_6 : Submodule.span ℂ (Set.range fun i => field σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space2 N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact h_eq_hyp_8408 _ hV _ (matrix_linear_prop_of_submodule_lem_90 hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, h_step_hyp_10998, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => field σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [h_step_hyp_10998, mvpoly_poly_submodule_exists_lem_6, h2] at h1
    simpa using h1.symm
  refine ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, ?_⟩
  exact hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective

private lemma cont_eq_of_mvpoly_poly_lem_2 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => wittSubspaceDef_430 fun a => field σ (μ a) y := by
  have : (fun y => wittSubspaceDef_430 fun a => field σ (μ a) y) = fun y m => eval y (mvpolyPolyCardDef_6 σ μ m) :=
    funext fun y => (matrix_linear_eq_of_mvpoly_poly_lem_26 σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma disjoint_eventually_lem (hG : CoreArithmeticStruct482) {y : Space2 N} (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => field σ (μ a) x :=
  ((cont_eq_of_mvpoly_poly_lem_2 σ μ).continuousAt.eventually_ne ((lin_indep_iff_lem_2 hG _).2 hμ)).mono
    fun _ hx => (lin_indep_iff_lem_2 hG _).1 hx

private lemma deriv_prop_of_diff_lem {X : ℂ → Space2 N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (h_mem_hyp_2430 : ∀ᶠ t in 𝓝 z, X t ∈ C.matrix_linear_nonempty_lem_12) : C.ConvexMeasureConeNs6 (X z) (deriv X z) := by
  intro j
  have h1 := has_deriv_eq_of_mvpoly_poly_lem_4 (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := h_mem_hyp_2430.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

private lemma complex_analytic_eventually_of_analytic_lem (hG : CoreArithmeticStruct482)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → Space2 N} {z : ℂ} (hX : ContinuousAt X z) (h_mem_hyp_2430 : ∀ᶠ t in 𝓝 z, X t ∈ C.matrix_linear_nonempty_lem_12)
    (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    ∀ᶠ t in 𝓝 z, C.IsFrame (X t) (fun a => field σ (μ a) (X t)) := by
  filter_upwards [h_mem_hyp_2430, hX.tendsto.eventually (disjoint_eventually_lem hG hμ)] with t ht core_arithmetic_eq_lem_15176
  exact ⟨ht, fun a => matrix_linear_prop_of_submodule_lem_90 hs ht _, core_arithmetic_eq_lem_15176⟩

private lemma deriv_log_eq_of_mvpoly_poly_lem (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → Space2 N} {B : ℂ → Fin (n + 1) → Space2 N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z)
    (hF : ∀ᶠ t in 𝓝 z, C.IsFrame (X t) (B t)) (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    derivDef_60 (fun t => Real.log (matrixMatrixDef_4 (B t))) z 1 = mvpolyPolyMatrixDef_8 σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => field σ (μ a) (X t)) z :=
    polynomial_rings_eq_of_mvpoly_poly_lem_204 (fun a l => σ (μ a) l) hX
  have h_mem_hyp_2074 : ∀ᶠ t in 𝓝 z, ∀ a, field σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t)) :=
    hF.mono fun t ht a => ((hC N n C).2.2 (X t) ht.1).2.2.1 (B t) ht _ (matrix_linear_prop_of_submodule_lem_90 hs ht.1 _)
  rw [deriv_log_eq_of_lin_indep_lem hL hG hB hF.self_of_nhds.2.2,
    deriv_eq_of_lin_indep_submodule_lem hG hB hB' hF.self_of_nhds.2.2 hμ h_mem_hyp_2074]
  have : (fun t => wittSubspaceDef_430 fun a => field σ (μ a) (X t)) = fun t m => eval (X t) (mvpolyPolyCardDef_6 σ μ m) :=
    funext fun t => (matrix_linear_eq_of_mvpoly_poly_lem_26 σ μ (X t)).symm
  rw [this, (has_deriv_eq_of_mvpoly_poly_lem_2 (mvpolyPolyCardDef_6 σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

private lemma log_eventually_lem_42 (hC : IsMvpolyPolyCompactIffPred) {y W : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hW : C.ConvexMeasureConeNs6 y W) :
    ∃ X : ℂ → Space2 N, AnalyticAt ℂ X 0 ∧ X 0 = y ∧ deriv X 0 = W ∧ ∀ᶠ t in 𝓝 0, X t ∈ C.matrix_linear_nonempty_lem_12 := by
  obtain ⟨-, ⟨V, hV⟩, h_eq_hyp_8408, h_norm_hyp_100, -⟩ := (hC N n C).2.2 y hy
  obtain ⟨χ, h_step_hyp_54714, h_eq_hyp_5496, h_step_hyp_25752⟩ := h_norm_hyp_100 V hV
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_eq_hyp_8408 _ hV W hW)
  set b : Space2 n := fun j => c j.succ
  have h_le_hyp_8654 : χ 0 = y := by simpa [derivDef_128] using congrFun h_eq_hyp_5496 0
  have hb : b = ∑ j, b j • convexMeasureDef_898 j := by
    ext i
    simp [convexMeasureDef_898, Pi.single_apply]
  have diff_deriv_eq_lem_12 : fderiv ℂ χ 0 b = ∑ j, c j.succ • V j := by
    conv_lhs => rw [hb]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simpa [derivDef_128] using congrFun h_eq_hyp_5496 j.succ
  have h1 : HasDerivAt (fun t : ℂ => 1 + t * c 0) (c 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (c 0)).const_add 1
  have h2 : HasDerivAt (fun t : ℂ => t • b) ((1 : ℂ) • b) 0 := (hasDerivAt_id (0 : ℂ)).smul_const b
  have h3 : HasDerivAt (fun t : ℂ => χ (t • b)) (fderiv ℂ χ 0 ((1 : ℂ) • b)) 0 :=
    h_step_hyp_54714.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
  have ht : Tendsto (fun t : ℂ => t • b) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℂ => t • b := by fun_prop
    simpa using hcont.tendsto 0
  have coeff_ne_zero_of_val_lem : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t * c 0 ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp)
  refine ⟨fun t => (1 + t * c 0) • χ (t • b), ?_, by simp [h_le_hyp_8654], ?_, ?_⟩
  · exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).smul
      (h_step_hyp_54714.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp))
  · have h4 : HasDerivAt (fun t : ℂ => (1 + t * c 0) • χ (t • b)) _ 0 := h1.smul h3
    rw [h4.deriv, ← hc, Fin.sum_univ_succ]
    simp [h_le_hyp_8654, diff_deriv_eq_lem_12, b, add_comm]
  · filter_upwards [ht.eventually h_step_hyp_25752, coeff_ne_zero_of_val_lem] with t h1 h2
    exact (((hC N n C).2.2 _ h1.1).1 _ h2).1

private lemma matrix_linear_eq_of_lin_indep_lem_26 (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y) (hW : C.ConvexMeasureConeNs6 y W) :
    mvpolyPolyMatrixDef_8 σ μ y W = mvpolyPolyMatrixDef_8 σ ν y W := by
  obtain ⟨X, hX, h_step_hyp_61424, h_mem_hyp_2866, h_le_hyp_15196⟩ := log_eventually_lem_42 hC hy hW
  subst h_step_hyp_61424 h_mem_hyp_2866
  have hF := complex_analytic_eventually_of_analytic_lem hG hs hX.continuousAt h_le_hyp_15196 hμ
  rw [← deriv_log_eq_of_mvpoly_poly_lem hL hG hC hs hX (polynomial_rings_eq_of_mvpoly_poly_lem_204 (fun a l => σ (μ a) l) hX) hF hμ,
    ← deriv_log_eq_of_mvpoly_poly_lem hL hG hC hs hX (polynomial_rings_eq_of_mvpoly_poly_lem_204 (fun a l => σ (μ a) l) hX) hF hν]

private lemma matrix_linear_eq_of_lin_indep_lem_34 (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : Space2 N} {c : ℂ} (hc : c ≠ 0) (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) (c • y)) (hW : C.ConvexMeasureConeNs6 y W) :
    mvpolyPolyMatrixDef_8 σ μ y W = mvpolyPolyMatrixDef_8 σ ν (c • y) (c • W) := by
  obtain ⟨X, hX, h_step_hyp_61424, h_mem_hyp_2866, h_le_hyp_15196⟩ := log_eventually_lem_42 hC hy hW
  subst h_step_hyp_61424 h_mem_hyp_2866
  have hF := complex_analytic_eventually_of_analytic_lem hG hs hX.continuousAt h_le_hyp_15196 hμ
  have hB := polynomial_rings_eq_of_mvpoly_poly_lem_204 (fun a l => σ (μ a) l) hX
  have hF' : ∀ᶠ t in 𝓝 0, C.IsFrame (c • X t) (fun a => field σ (μ a) (X t)) := by
    filter_upwards [hF] with t ht
    have h := ((hC N n C).2.2 (X t) ht.1).1 c hc
    exact ⟨h.1, fun a => h.2 _ (ht.2.1 a), ht.2.2⟩
  have h_subset_hyp_160 : AnalyticAt ℂ (fun t => c • X t) 0 := hX.const_smul (c := c)
  have e := deriv_log_eq_of_mvpoly_poly_lem (X := fun t => c • X t) (B := fun t a => field σ (μ a) (X t)) (μ := ν) hL hG hC hs
    h_subset_hyp_160 hB hF' hν
  rw [← deriv_const_smul c hX.differentiableAt]
  exact (deriv_log_eq_of_mvpoly_poly_lem (B := fun t a => field σ (μ a) (X t)) hL hG hC hs hX hB hF hμ).symm.trans e

private lemma matrix_linear_eq_zero_of_lin_indep_lem_2 (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    mvpolyPolyMatrixDef_8 σ μ y y = 0 := by
  have coeff_ne_zero_of_val_lem : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) (by simp)
  have hF : ∀ᶠ t in 𝓝 (0 : ℂ), C.IsFrame ((1 + t) • y) (fun a => field σ (μ a) y) := by
    filter_upwards [coeff_ne_zero_of_val_lem] with t ht
    have h := ((hC N n C).2.2 y hy).1 _ ht
    exact ⟨h.1, fun a => h.2 _ (matrix_linear_prop_of_submodule_lem_90 hs hy _), hμ⟩
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have e := deriv_log_eq_of_mvpoly_poly_lem hL hG hC hs (X := fun t : ℂ => (1 + t) • y) (by fun_prop) analyticAt_const hF
    (by simpa using hμ)
  rw [hd.deriv] at e
  simpa [derivDef_60] using e.symm

private lemma matrix_linear_eq_of_lin_indep_submodule_lem_2 (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (V : Space2 N) :
    C.ConvexMeasureConeNs6 y (matrixDef_190 (fun a => field σ (μ a) y) *ᵥ V) :=
  (submodule_iff_of_lin_indep_lem_2 hC hs hy hμ _).1 (submodule_mem_lem_248 _ V)

private lemma matrix_linear_eq_of_lin_indep_submodule_lem_10 (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (hW : C.ConvexMeasureConeNs6 y W) :
    matrixDef_190 (fun a => field σ (μ a) y) *ᵥ W = W :=
  matrix_linear_eq_of_lin_indep_submodule_lem hμ ((submodule_iff_of_lin_indep_lem_2 hC hs hy hμ W).2 hW)

private lemma matrix_linear_eq_of_lin_indep_submodule_lem_28 (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y y' : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hy' : y' ∈ C.matrix_linear_nonempty_lem_12) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y') (h : ∀ W, C.ConvexMeasureConeNs6 y W ↔ C.ConvexMeasureConeNs6 y' W) :
    matrixDef_190 (fun a => field σ (μ a) y) = matrixDef_190 (fun a => field σ (ν a) y') :=
  matrix_linear_eq_of_lin_indep_submodule_lem_30 hμ hν (Submodule.ext fun W => by rw [submodule_iff_of_lin_indep_lem_2 hC hs hy hμ, submodule_iff_of_lin_indep_lem_2 hC hs hy' hν, h])

end Cone

open Classical in
private def matrix_linear_dvd_of_ideal_prime_lem (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : Space2 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.matrix_linear_nonempty_lem_12 ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y then
    matrixMvpolyPolyDef_4 σ h.2.choose y else 0

private lemma matrix_linear_eq_of_mvpoly_poly_lem_592 {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin R}
    (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    matrix_linear_dvd_of_ideal_prime_lem C σ y = matrixMvpolyPolyDef_4 σ μ y := by
  have h : y ∈ C.matrix_linear_nonempty_lem_12 ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := ⟨hy, μ, hμ⟩
  unfold matrix_linear_dvd_of_ideal_prime_lem
  split_ifs
  have hν := h.2.choose_spec
  apply matrix_linear_eq_of_matrix_lem_332
  intro V
  rw [matrix_linear_eq_of_mvpoly_poly_lem_472, matrix_linear_eq_of_mvpoly_poly_lem_472, matrix_linear_eq_of_lin_indep_submodule_lem_28 hC hs hy hy hν hμ fun _ => Iff.rfl,
    matrix_linear_eq_of_lin_indep_lem_26 hL hG hC hs hy hν hμ (matrix_linear_eq_of_lin_indep_submodule_lem_2 hC hs hy hμ V)]

theorem matrix_linear_eq_lem_5370 : MatrixLinearNs842 := by
  intro hL hG hC N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C
  have h_step_hyp_24966 : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨matrix_linear_dvd_of_ideal_prime_lem C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := lin_indep_eq_of_submodule_lem hC hs hy₀
    have heq : matrix_linear_dvd_of_ideal_prime_lem C σ =ᶠ[𝓝[C.matrix_linear_nonempty_lem_12] y₀] matrixMvpolyPolyDef_4 σ μ := by
      filter_upwards [self_mem_nhdsWithin, (disjoint_eventually_lem hG hμ).filter_mono nhdsWithin_le_nhds] with y hy core_arithmetic_eq_lem_15176
      exact matrix_linear_eq_of_mvpoly_poly_lem_592 hL hG hC hs hy core_arithmetic_eq_lem_15176
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (matrix_linear_eq_of_mvpoly_poly_lem_592 hL hG hC hs hy₀ hμ)
    have hF : Continuous fun y => fun a => field σ (μ a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := cont_eq_of_lin_indep_lem hF.continuousAt hμ
    have matrix_eq_zero_lem_168 := (mvpoly_poly_cont_eq_lem_8 (mvpolyPolyCardDef_6 σ μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => matrixDef_854 (wittSubspaceDef_430 fun a => field σ (μ a) y)) y₀ :=
      (cont_eq_lem_188 ((lin_indep_iff_lem_2 hG _).2 hμ)).comp
        (f := fun y => wittSubspaceDef_430 fun a => field σ (μ a) y) (cont_eq_of_mvpoly_poly_lem_2 σ μ).continuousAt
    unfold matrixMvpolyPolyDef_4
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := lin_indep_eq_of_submodule_lem hC hs hy
    have hK := matrix_linear_eq_of_mvpoly_poly_lem_592 hL hG hC hs hy hμ
    have h_eq_hyp_4230 : (matrixMvpolyPolyDef_4 σ μ y).PosSemidef :=
      (matrix_linear_ne_zero_lem_452 hG ((lin_indep_iff_lem_2 hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨h_mem_hyp_3948, ⟨V, hV⟩, -⟩ := (hC N n C).2.2 y hy
    refine ⟨by rw [hK]; exact h_eq_hyp_4230, ?_, fun c hc => ?_⟩
    · have hyT : C.ConvexMeasureConeNs6 y y := by simpa using hV.2.1 0
      rw [hK, h_step_hyp_24966, ← h_eq_hyp_4230.dotProduct_mulVec_zero_iff, matrix_linear_eq_of_mvpoly_poly_lem_472,
        matrix_linear_eq_of_lin_indep_submodule_lem_10 hC hs hy              hμ hyT]
      simpa using matrix_linear_eq_zero_of_lin_indep_lem_2 hL hG hC    hs hy hμ
    · obtain ⟨h_mem_hyp_4048, htan⟩ := h_mem_hyp_3948 c hc
      obtain ⟨ν, hν⟩ := lin_indep_eq_of_submodule_lem hC hs h_mem_hyp_4048
      have hiff : ∀ W, C.ConvexMeasureConeNs6 (c • y) W ↔ C.ConvexMeasureConeNs6 y W := fun W =>
        ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using ((hC N n C).2.2 _ h_mem_hyp_4048).1 c⁻¹ (inv_ne_zero hc) |>.2 W h,
          htan W⟩
      rw [hK, matrix_linear_eq_of_mvpoly_poly_lem_592 hL hG hC hs h_mem_hyp_4048 hν]
      have hm : matrixMvpolyPolyDef_4 σ μ y = (‖c‖ ^ 2 : ℝ) • matrixMvpolyPolyDef_4 σ ν (c • y) := by
        apply matrix_linear_eq_of_matrix_lem_332
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, matrix_linear_eq_of_mvpoly_poly_lem_472, matrix_linear_eq_of_mvpoly_poly_lem_472,
          matrix_linear_eq_of_lin_indep_submodule_lem_28 hC hs h_mem_hyp_4048 hy hν hμ hiff]
        have hT := matrix_linear_eq_of_lin_indep_submodule_lem_2 hC hs hy hμ W
        have key := matrix_linear_eq_of_lin_indep_lem_34 hL hG hC hs hc hy hμ hν (matrix_linear_prop_lem_478 hT c⁻¹)
        rw [smul_inv_smul₀ hc, norm_eq_of_mvpoly_poly_lem_4] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X B z hX hB hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := lin_indep_eq_of_submodule_lem hC hs hy
    rw [convexMeasureDef_116, matrix_linear_eq_of_mvpoly_poly_lem_592 hL hG hC hs hy hμ, h_step_hyp_24966, matrix_linear_eq_of_mvpoly_poly_lem_472, Complex.ofReal_re,
      matrix_linear_eq_of_lin_indep_submodule_lem_10 hC hs hy hμ (deriv_prop_of_diff_lem hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact deriv_log_eq_of_mvpoly_poly_lem hL hG hC hs hX hB hF hμ

end Arithmetic2.Hyperbolic
