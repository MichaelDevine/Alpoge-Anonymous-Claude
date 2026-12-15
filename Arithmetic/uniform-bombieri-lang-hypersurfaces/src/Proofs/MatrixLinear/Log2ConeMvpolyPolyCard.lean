import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1258MatrixDetDeriv
import Proofs.MatrixLinear.MatrixLinearNs914WittSubspace430
import Proofs.MatrixLinear.MatrixLinearNs2784Matrix190

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2

open ConvexMeasureNs1032.MatrixLinearNs842.PolynomialRingsNs1258 ConvexMeasureNs1032.MatrixLinearNs842.MatrixLinearNs914
  ConvexMeasureNs1032.MatrixLinearNs842.MatrixLinearNs2784 MvPolynomial

variable {N n R M : ℕ}

private def mvpolyPolyCardDef_16 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : Space2 N) : Space2 M :=
  fun l => eval y (σ i l)

private def mvpolyPolyCardDef_6 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin M)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin M)).symm m b)).det

private lemma matrix_linear_eq_of_mvpoly_poly_lem_26 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : Space2 N) : (fun m => eval y (mvpolyPolyCardDef_6 σ μ m)) = wittSubspaceDef_430 (fun a => mvpolyPolyCardDef_16 σ (μ a) y) := by
  funext m
  simp only [mvpolyPolyCardDef_6, wittSubspaceDef_430, mvpolyPolyMvpolyDef, mvpolyPolyCardDef_16]
  rw [RingHom.map_det]
  rfl

private lemma cont_eq_of_mvpoly_poly_lem_26 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => wittSubspaceDef_430 fun a => mvpolyPolyCardDef_16 σ (μ a) y := by
  have : (fun y => wittSubspaceDef_430 fun a => mvpolyPolyCardDef_16 σ (μ a) y) = fun y m => eval y (mvpolyPolyCardDef_6 σ μ m) :=
    funext fun y => (matrix_linear_eq_of_mvpoly_poly_lem_26 σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma lin_indep_eventually_of_mvpoly_poly_lem (hG : CoreArithmeticStruct482) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {y : Space2 N} (hμ : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 σ (μ a) x :=
  ((cont_eq_of_mvpoly_poly_lem_26 σ μ).continuousAt.eventually_ne ((lin_indep_iff_lem_2 hG _).2 hμ)).mono
    fun _ hx => (lin_indep_iff_lem_2 hG _).1 hx

private lemma mvpoly_poly_eq_lem_864 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ)
    (y : Space2 N) : eval (c • y) p = c ^ d * eval y p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hs]
  ring

private lemma matrix_linear_eq_of_mvpoly_poly_lem_96 {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ} {d : ℕ} (hσ : ∀ i l, (σ i l).IsHomogeneous d)
    (c : ℂ) (y : Space2 N) (i : Fin R) : mvpolyPolyCardDef_16 σ i (c • y) = c ^ d • mvpolyPolyCardDef_16 σ i y := by
  funext l
  simp [mvpolyPolyCardDef_16, mvpoly_poly_eq_lem_864 (hσ i l)]

private def mvpolyPolyMatrixDef_8 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : Space2 N) : ℝ :=
  matrixNormDef (wittSubspaceDef_430 fun a => mvpolyPolyCardDef_16 σ (μ a) y) (matrixDetDerivDef (mvpolyPolyCardDef_6 σ μ) y *ᵥ W)

private def matrixMvpolyPolyDef_4 (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) {S : ℕ}
    (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y : Space2 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (matrixDetDerivDef (mvpolyPolyCardDef_6 ρ μ) y * matrixDef_190 (fun a => mvpolyPolyCardDef_16 σ (ν a) y))ᴴ *
    matrixDef_854 (wittSubspaceDef_430 fun a => mvpolyPolyCardDef_16 ρ (μ a) y) *
      (matrixDetDerivDef (mvpolyPolyCardDef_6 ρ μ) y * matrixDef_190 (fun a => mvpolyPolyCardDef_16 σ (ν a) y))

private lemma matrix_linear_eq_of_mvpoly_poly_lem_472 (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    {S : ℕ} (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y V : Space2 N) :
    star V ⬝ᵥ matrixMvpolyPolyDef_4 ρ μ σ ν y *ᵥ V = (mvpolyPolyMatrixDef_8 ρ μ y (matrixDef_190 (fun a => mvpolyPolyCardDef_16 σ (ν a) y) *ᵥ V) : ℂ) := by
  rw [matrixMvpolyPolyDef_4, matrix_linear_eq_of_matrix_lem_836, matrix_linear_eq_lem_7448, mvpolyPolyMatrixDef_8,
    ← mulVec_mulVec]

private lemma norm_eq_lem_150 (y V : Space2 N) (a : ℂ) : matrixNormDef y (a • V) = ‖a‖ ^ 2 * matrixNormDef y V := by
  simp only [matrixNormDef, matrixNormSumDef, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma norm_eq_of_mvpoly_poly_lem_4 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : Space2 N) (a : ℂ) : mvpolyPolyMatrixDef_8 σ μ y (a • W) = ‖a‖ ^ 2 * mvpolyPolyMatrixDef_8 σ μ y W := by
  rw [mvpolyPolyMatrixDef_8, mulVec_smul, norm_eq_lem_150, mvpolyPolyMatrixDef_8]

private lemma deriv_log_eq_of_mvpoly_poly_lem (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {X : ℂ → Space2 N} {B : ℂ → Fin (n + 1) → Space2 M} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hB : AnalyticAt ℂ B z) (hli : LinearIndependent ℂ (B z))
    (hμ : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 σ (μ a) (X z))
    (h_mem_hyp_2074 : ∀ᶠ t in 𝓝 z, ∀ a, mvpolyPolyCardDef_16 σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t))) :
    derivDef_60 (fun t => Real.log (matrixMatrixDef_4 (B t))) z 1 = mvpolyPolyMatrixDef_8 σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => mvpolyPolyCardDef_16 σ (μ a) (X t)) z :=
    polynomial_rings_eq_of_mvpoly_poly_lem_204 (fun a l => σ (μ a) l) hX
  rw [deriv_log_eq_of_lin_indep_lem hL hG hB hli, deriv_eq_of_lin_indep_submodule_lem hG hB hB' hli hμ h_mem_hyp_2074]
  have : (fun t => wittSubspaceDef_430 fun a => mvpolyPolyCardDef_16 σ (μ a) (X t)) = fun t m => eval (X t) (mvpolyPolyCardDef_6 σ μ m) :=
    funext fun t => (matrix_linear_eq_of_mvpoly_poly_lem_26 σ μ (X t)).symm
  rw [this, (has_deriv_eq_of_mvpoly_poly_lem_2 (mvpolyPolyCardDef_6 σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

private lemma matrix_linear_prop_lem_478 {C : Cone N n} {y V : Space2 N} (h : C.ConvexMeasureConeNs6 y V) (a : ℂ) :
    C.ConvexMeasureConeNs6 y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {ν : Fin (n + 1) → Fin R}

private lemma matrix_linear_prop_of_submodule_lem_34
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyPolyCardDef_16 σ i y))
    {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (i : Fin R) : C.ConvexMeasureConeNs6 y (mvpolyPolyCardDef_16 σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma submodule_iff_of_lin_indep_lem_2 (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyPolyCardDef_16 σ i y))
    {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hν : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 σ (ν a) y) (W : Space2 N) :
    W ∈ Submodule.span ℂ (Set.range fun a => mvpolyPolyCardDef_16 σ (ν a) y) ↔ C.ConvexMeasureConeNs6 y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => matrix_linear_prop_of_submodule_lem_34 hs hy _, hν⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨ν a, rfl⟩

private lemma lin_indep_eq_of_submodule_lem_6 (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyPolyCardDef_16 σ i y))
    {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) : ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 σ (ν a) y := by
  obtain ⟨-, ⟨V, hV⟩, h_eq_hyp_8408, -⟩ := (hC N n C).2.2 y hy
  have mvpoly_poly_submodule_exists_lem_6 : Submodule.span ℂ (Set.range fun i => mvpolyPolyCardDef_16 σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space2 N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact h_eq_hyp_8408 _ hV _ (matrix_linear_prop_of_submodule_lem_34 hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, h_step_hyp_10998, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => mvpolyPolyCardDef_16 σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [h_step_hyp_10998, mvpoly_poly_submodule_exists_lem_6, h2] at h1
    simpa using h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma deriv_prop_of_diff_lem {X : ℂ → Space2 N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (h_mem_hyp_2430 : ∀ᶠ t in 𝓝 z, X t ∈ C.matrix_linear_nonempty_lem_12) : C.ConvexMeasureConeNs6 (X z) (deriv X z) := by
  intro j
  have h1 := has_deriv_eq_of_mvpoly_poly_lem_4 (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := h_mem_hyp_2430.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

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

private lemma matrix_linear_eq_of_lin_indep_submodule_lem_2 (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyPolyCardDef_16 σ i y))
    {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hν : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 σ (ν a) y) (V : Space2 N) :
    C.ConvexMeasureConeNs6 y (matrixDef_190 (fun a => mvpolyPolyCardDef_16 σ (ν a) y) *ᵥ V) :=
  (submodule_iff_of_lin_indep_lem_2 hC hs hy hν _).1 (submodule_mem_lem_248 _ V)

private lemma matrix_linear_eq_of_lin_indep_submodule_lem_10 (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyPolyCardDef_16 σ i y))
    {y W : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hν : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 σ (ν a) y) (hW : C.ConvexMeasureConeNs6 y W) :
    matrixDef_190 (fun a => mvpolyPolyCardDef_16 σ (ν a) y) *ᵥ W = W :=
  matrix_linear_eq_of_lin_indep_submodule_lem hν ((submodule_iff_of_lin_indep_lem_2 hC hs hy hν W).2 hW)

private lemma matrix_linear_eq_of_lin_indep_submodule_lem_8 (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyPolyCardDef_16 σ i y))
    {ν' : Fin (n + 1) → Fin R} {y y' : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hy' : y' ∈ C.matrix_linear_nonempty_lem_12)
    (hν : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 σ (ν a) y) (hν' : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 σ (ν' a) y')
    (h : ∀ W, C.ConvexMeasureConeNs6 y W ↔ C.ConvexMeasureConeNs6 y' W) :
    matrixDef_190 (fun a => mvpolyPolyCardDef_16 σ (ν a) y) = matrixDef_190 (fun a => mvpolyPolyCardDef_16 σ (ν' a) y') :=
  matrix_linear_eq_of_lin_indep_submodule_lem_30 hν hν' (Submodule.ext fun W => by rw [submodule_iff_of_lin_indep_lem_2 hC hs hy hν, submodule_iff_of_lin_indep_lem_2 hC hs hy' hν', h])

end Cone

section Pair

variable {C : Pair N n}

private lemma finrank_submodule_eq_lem_16 {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => mvpolyPolyCardDef_16 C.value i y)) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma lin_indep_eq_lem_54 {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    ∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 C.value (μ a) y := by
  obtain ⟨κ, a, ha, h_step_hyp_10998, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => mvpolyPolyCardDef_16 C.value i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    rw [h_step_hyp_10998, finrank_submodule_eq_lem_16 hy] at h1
    exact h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma submodule_mem_of_lin_indep_lem {y : Space2 N} {μ : Fin (n + 1) → Fin C.R} (hy : y ∈ C.matrix_linear_nonempty_lem_12)
    (hμ : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 C.value (μ a) y) (i : Fin C.R) :
    mvpolyPolyCardDef_16 C.value i y ∈ Submodule.span ℂ (Set.range fun a => mvpolyPolyCardDef_16 C.value (μ a) y) := by
  have hle : Submodule.span ℂ (Set.range fun a => mvpolyPolyCardDef_16 C.value (μ a) y) ≤
      Submodule.span ℂ (Set.range fun i => mvpolyPolyCardDef_16 C.value i y) :=
    Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨μ a, rfl⟩)
  rw [Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hμ, finrank_submodule_eq_lem_16 hy, Fintype.card_fin])]
  exact Submodule.subset_span ⟨i, rfl⟩

private lemma submodule_mem_lem_404 (hP : IsSumIffPred8) {y : Space2 N} {c : Fin n → Space2 C.R}
    (hc : C.LinearRecurrenceNs4 y c) (i : Fin C.R) : mvpolyPolyCardDef_16 C.value i y ∈ Submodule.span ℂ (Set.range (C.mvpolyPolyCoeffDef y c)) := by
  obtain ⟨a₀, a, h, -⟩ := ((hP N n C y hc.1).2.1 c hc).1 (Pi.single i 1)
  have artin_galois_le_lem_3434 : schemes_curves_prop_lem_8 C.value y (Pi.single i 1) = mvpolyPolyCardDef_16 C.value i y := by
    funext l
    simp [schemes_curves_prop_lem_8, mvpolyPolyCardDef_16, Pi.single_apply]
  rw [← artin_galois_le_lem_3434, h]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
  simp [Pair.mvpolyPolyCoeffDef]

private lemma matrix_linear_eq_of_mvpoly_poly_lem_110 (p : MvPolynomial (Fin N) ℂ) {X : ℂ → Space2 N} {z : ℂ}
    (hX : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun t => eval (X t) p) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hX.eventually_analyticAt] with s hs
  exact (has_deriv_eq_of_mvpoly_poly_lem_4 p hs.differentiableAt.hasDerivAt).differentiableAt

private lemma matrix_linear_eq_lem_5894 {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun t => C.mvpolyPolyCoeffDef (X t) (c t)) z := by
  rw [analyticAt_pi_iff]
  intro a
  rw [analyticAt_pi_iff]
  intro l
  cases a using Fin.cases with
  | zero => simpa [Pair.mvpolyPolyCoeffDef] using matrix_linear_eq_of_mvpoly_poly_lem_110 (C.euler l) hX
  | succ j =>
    simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_succ, schemes_curves_prop_lem_8]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (matrix_linear_eq_of_mvpoly_poly_lem_110 _ hX)

private lemma matrix_linear_eq_of_lin_indep_lem_26 (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) {μ μ' : Fin (n + 1) → Fin C.R}
    {y W : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hμ : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 C.value (μ a) y)
    (hμ' : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 C.value (μ' a) y) (hW : C.ConvexMeasureConeNs6 y W) :
    mvpolyPolyMatrixDef_8 C.value μ y W = mvpolyPolyMatrixDef_8 C.value μ' y W := by
  obtain ⟨X, hX, h_step_hyp_61424, h_mem_hyp_2866, h_le_hyp_15196⟩ := log_eventually_lem_42 hC hy hW
  subst h_step_hyp_61424 h_mem_hyp_2866
  have hB : AnalyticAt ℂ (fun t a => mvpolyPolyCardDef_16 C.value (μ a) (X t)) 0 :=
    polynomial_rings_eq_of_mvpoly_poly_lem_204 (fun a l => C.value (μ a) l) hX
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝 0, X t ∈ C.matrix_linear_nonempty_lem_12 ∧ LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 C.value (μ a) (X t) :=
    h_le_hyp_15196.and (hX.continuousAt.tendsto.eventually (lin_indep_eventually_of_mvpoly_poly_lem hG hμ))
  rw [← deriv_log_eq_of_mvpoly_poly_lem hL hG hX hB hμ hμ (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun t ht a => submodule_mem_of_lin_indep_lem ht.1 ht.2 _),
    ← deriv_log_eq_of_mvpoly_poly_lem hL hG hX hB hμ hμ' (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun t ht a => submodule_mem_of_lin_indep_lem ht.1 ht.2 _)]

private lemma matrix_linear_eq_of_lin_indep_lem_34 (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) {μ ν : Fin (n + 1) → Fin C.R}
    {y W : Space2 N} {c : ℂ} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hμ : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 C.value (ν a) (c • y)) (hW : C.ConvexMeasureConeNs6 y W) :
    mvpolyPolyMatrixDef_8 C.value μ y W = mvpolyPolyMatrixDef_8 C.value ν (c • y) (c • W) := by
  obtain ⟨X, hX, h_step_hyp_61424, h_mem_hyp_2866, h_le_hyp_15196⟩ := log_eventually_lem_42 hC hy hW
  subst h_step_hyp_61424 h_mem_hyp_2866
  have hB : AnalyticAt ℂ (fun t a => mvpolyPolyCardDef_16 C.value (μ a) (X t)) 0 :=
    polynomial_rings_eq_of_mvpoly_poly_lem_204 (fun a l => C.value (μ a) l) hX
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝 0, X t ∈ C.matrix_linear_nonempty_lem_12 ∧ LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 C.value (μ a) (X t) :=
    h_le_hyp_15196.and (hX.continuousAt.tendsto.eventually (lin_indep_eventually_of_mvpoly_poly_lem hG hμ))
  have e1 := deriv_log_eq_of_mvpoly_poly_lem hL hG hX hB hμ hμ (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun t ht a => submodule_mem_of_lin_indep_lem ht.1 ht.2 _)
  have e2 := deriv_log_eq_of_mvpoly_poly_lem (X := fun t => c • X t) (μ := ν) hL hG (hX.const_smul (c := c)) hB hμ hν
    (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun t ht a => by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_96 C.degrees.2.1]
      exact Submodule.smul_mem _ _ (submodule_mem_of_lin_indep_lem ht.1 ht.2 _))
  rw [← deriv_const_smul c hX.differentiableAt]
  exact e1.symm.trans e2

private lemma matrix_linear_eq_zero_of_lin_indep_lem_2 (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) {μ : Fin (n + 1) → Fin C.R} {y : Space2 N}
    (hμ : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 C.value (μ a) y) : mvpolyPolyMatrixDef_8 C.value μ y y = 0 := by
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have hX : AnalyticAt ℂ (fun t : ℂ => (1 + t) • y) 0 := (analyticAt_const.add analyticAt_id).smul analyticAt_const
  have hB : AnalyticAt ℂ (fun (_ : ℂ) a => mvpolyPolyCardDef_16 C.value (μ a) y) 0 := analyticAt_const
  have hμ0 : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 C.value (μ a) ((1 + (0 : ℂ)) • y) := by
    rw [add_zero, one_smul]
    exact hμ
  have h_mem_hyp_2074 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a, mvpolyPolyCardDef_16 C.value (μ a) ((1 + t) • y) ∈
      Submodule.span ℂ (Set.range fun a => mvpolyPolyCardDef_16 C.value (μ a) y) := Eventually.of_forall fun t a => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_96 C.degrees.2.1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have e := deriv_log_eq_of_mvpoly_poly_lem hL hG hX hB hμ hμ0 h_mem_hyp_2074
  rw [hd.deriv] at e
  simpa [derivDef_60] using e.symm

end Pair

open Classical in
private def matrix_linear_dvd_of_ideal_prime_lem (C : Pair N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : Space2 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.matrix_linear_nonempty_lem_12 ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 σ (ν a) y then
    matrixMvpolyPolyDef_4 C.value h.2.1.choose σ h.2.2.choose y else 0

private lemma matrix_linear_eq_of_mvpoly_poly_lem_592 {C : Pair N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin C.R}
    {ν : Fin (n + 1) → Fin R} (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred)
    (hs : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ V, C.ConvexMeasureConeNs6 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyPolyCardDef_16 σ i y))
    {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hμ : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 σ (ν a) y) : matrix_linear_dvd_of_ideal_prime_lem C σ y = matrixMvpolyPolyDef_4 C.value μ σ ν y := by
  have h : y ∈ C.matrix_linear_nonempty_lem_12 ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => mvpolyPolyCardDef_16 σ (ν a) y := ⟨hy, ⟨μ, hμ⟩, ν, hν⟩
  rw [matrix_linear_dvd_of_ideal_prime_lem, dite_eq_left h]
  apply matrix_linear_eq_of_matrix_lem_332
  intro V
  rw [matrix_linear_eq_of_mvpoly_poly_lem_472, matrix_linear_eq_of_mvpoly_poly_lem_472,
    matrix_linear_eq_of_lin_indep_submodule_lem_8 hC hs hy hy h.2.2.choose_spec hν fun _ => Iff.rfl,
    matrix_linear_eq_of_lin_indep_lem_26 hL hG hC hy h.2.1.choose_spec hμ (matrix_linear_eq_of_lin_indep_submodule_lem_2 hC hs hy hν V)]

theorem matrix_linear_eq_lem_5370 : MatrixLinearNs842 := by
  intro hL hG hC hP N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C.toCone
  have h_step_hyp_24966 : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨matrix_linear_dvd_of_ideal_prime_lem C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := lin_indep_eq_lem_54 hy₀
    obtain ⟨ν, hν⟩ := lin_indep_eq_of_submodule_lem_6 hC hs hy₀
    have heq : matrix_linear_dvd_of_ideal_prime_lem C σ =ᶠ[𝓝[C.matrix_linear_nonempty_lem_12] y₀] matrixMvpolyPolyDef_4 C.value μ σ ν := by
      filter_upwards [self_mem_nhdsWithin, (lin_indep_eventually_of_mvpoly_poly_lem hG hμ).filter_mono nhdsWithin_le_nhds,
        (lin_indep_eventually_of_mvpoly_poly_lem hG hν).filter_mono nhdsWithin_le_nhds] with y hy h1 h2
      exact matrix_linear_eq_of_mvpoly_poly_lem_592 hL hG hC hs hy h1 h2
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (matrix_linear_eq_of_mvpoly_poly_lem_592 hL hG hC hs hy₀ hμ hν)
    have hF : Continuous fun y => fun a => mvpolyPolyCardDef_16 σ (ν a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := cont_eq_of_lin_indep_lem hF.continuousAt hν
    have matrix_eq_zero_lem_168 := (mvpoly_poly_cont_eq_lem_8 (mvpolyPolyCardDef_6 C.value μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => matrixDef_854 (wittSubspaceDef_430 fun a => mvpolyPolyCardDef_16 C.value (μ a) y)) y₀ :=
      (cont_eq_lem_188 ((lin_indep_iff_lem_2 hG _).2 hμ)).comp
        (f := fun y => wittSubspaceDef_430 fun a => mvpolyPolyCardDef_16 C.value (μ a) y) (cont_eq_of_mvpoly_poly_lem_26 C.value μ).continuousAt
    unfold matrixMvpolyPolyDef_4
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := lin_indep_eq_lem_54 hy
    obtain ⟨ν, hν⟩ := lin_indep_eq_of_submodule_lem_6 hC hs hy
    have hK := matrix_linear_eq_of_mvpoly_poly_lem_592 hL hG hC hs hy hμ hν
    have h_eq_hyp_4230 : (matrixMvpolyPolyDef_4 C.value μ σ ν y).PosSemidef :=
      (matrix_linear_ne_zero_lem_452 hG ((lin_indep_iff_lem_2 hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨h_mem_hyp_3948, ⟨V, hV⟩, -⟩ := (hC N n C.toCone).2.2 y hy
    refine ⟨by rw [hK]; exact h_eq_hyp_4230, ?_, fun c hc => ?_⟩
    · have hyT : C.ConvexMeasureConeNs6 y y := by simpa using hV.2.1 0
      rw [hK, h_step_hyp_24966, ← h_eq_hyp_4230.dotProduct_mulVec_zero_iff, matrix_linear_eq_of_mvpoly_poly_lem_472,
        matrix_linear_eq_of_lin_indep_submodule_lem_10 hC hs hy              hν hyT]
      simpa using matrix_linear_eq_zero_of_lin_indep_lem_2 hL hG hμ
    · obtain ⟨h_mem_hyp_4048, htan⟩ := h_mem_hyp_3948 c hc
      obtain ⟨μ', hμ'⟩ := lin_indep_eq_lem_54 h_mem_hyp_4048
      obtain ⟨ν', hν'⟩ := lin_indep_eq_of_submodule_lem_6 hC hs h_mem_hyp_4048
      have hiff : ∀ W, C.ConvexMeasureConeNs6 (c • y) W ↔ C.ConvexMeasureConeNs6 y W := by
        intro W
        refine ⟨fun h => ?_, htan W⟩
        have h' := (((hC N n C.toCone).2.2 _ h_mem_hyp_4048).1 c⁻¹ (inv_ne_zero hc)).2 W h
        simpa [smul_smul, inv_mul_cancel₀ hc] using h'
      rw [hK, matrix_linear_eq_of_mvpoly_poly_lem_592 hL hG hC hs h_mem_hyp_4048 hμ' hν']
      have hm : matrixMvpolyPolyDef_4 C.value μ σ ν y = (‖c‖ ^ 2 : ℝ) • matrixMvpolyPolyDef_4 C.value μ' σ ν' (c • y) := by
        apply matrix_linear_eq_of_matrix_lem_332
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, matrix_linear_eq_of_mvpoly_poly_lem_472, matrix_linear_eq_of_mvpoly_poly_lem_472,
          matrix_linear_eq_of_lin_indep_submodule_lem_8 hC hs h_mem_hyp_4048 hy hν' hν hiff]
        have hT := matrix_linear_eq_of_lin_indep_submodule_lem_2 hC hs hy hν W
        have key := matrix_linear_eq_of_lin_indep_lem_34 hL hG hC hy hμ hμ' (matrix_linear_prop_lem_478 hT c⁻¹)
        rw [smul_inv_smul₀ hc, norm_eq_of_mvpoly_poly_lem_4] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X c z hX hc hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := lin_indep_eq_lem_54 hy
    obtain ⟨ν, hν⟩ := lin_indep_eq_of_submodule_lem_6 hC hs hy
    rw [convexMeasureDef_116, matrix_linear_eq_of_mvpoly_poly_lem_592 hL hG hC hs hy hμ hν, h_step_hyp_24966, matrix_linear_eq_of_mvpoly_poly_lem_472, Complex.ofReal_re,
      matrix_linear_eq_of_lin_indep_submodule_lem_10 hC hs hy hν (deriv_prop_of_diff_lem hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact deriv_log_eq_of_mvpoly_poly_lem hL hG hX (matrix_linear_eq_lem_5894 hX hc) hF.self_of_nhds.2 hμ
      (hF.mono fun t ht _ => submodule_mem_lem_404 hP ht _)

end Arithmetic2.Hyperbolic.Log2
