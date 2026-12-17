import Proofs.General.AuxLemmas649
import Proofs.Measure.MeasureMvpolyMatrix22
import Proofs.Measure.MeasureMatrixDet5
import Proofs.Measure.MeasureMatrixDet4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376

open AuxNs3344.AuxNs2117.MeasureMvpolyNs20 AuxNs3344.AuxNs2117.MeasureMatrixNs17
  AuxNs3344.AuxNs2117.MeasureMatrixNs59 MvPolynomial

variable {N n R M : ℕ}

private def mvpolyComplexEvalDef_28 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : AuxStruct22 N) : AuxStruct22 M :=
  fun l => eval y (σ i l)

private def mvpolyMatrixDetDef_3 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin M)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin M)).symm m b)).det

private lemma eval_eq_of_mvpoly_complex_lem_2 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : AuxStruct22 N) : (fun m => eval y (mvpolyMatrixDetDef_3 σ μ m)) = aux_decl_650 (fun a => mvpolyComplexEvalDef_28 σ (μ a) y) := by
  funext m
  simp only [mvpolyMatrixDetDef_3, aux_decl_650, aux_sym_14, mvpolyComplexEvalDef_28]
  rw [RingHom.map_det]
  rfl

private lemma continuous_of_mvpoly_complex_lem_6 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => aux_decl_650 fun a => mvpolyComplexEvalDef_28 σ (μ a) y := by
  have : (fun y => aux_decl_650 fun a => mvpolyComplexEvalDef_28 σ (μ a) y) = fun y m => eval y (mvpolyMatrixDetDef_3 σ μ m) :=
    funext fun y => (eval_eq_of_mvpoly_complex_lem_2 σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma lin_indep_complex_of_mvpoly_lem_2 (hG : sum_aux_7) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {y : AuxStruct22 N} (hμ : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 σ (μ a) x :=
  ((continuous_of_mvpoly_complex_lem_6 σ μ).continuousAt.eventually_ne ((lin_indep_complex_iff_lem hG _).2 hμ)).mono
    fun _ hx => (lin_indep_complex_iff_lem hG _).1 hx

private lemma eval_eq_lem_43 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ)
    (y : AuxStruct22 N) : eval (c • y) p = c ^ d * eval y p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hs]
  ring

private lemma eq_of_mvpoly_complex_lem_5 {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ} {d : ℕ} (hσ : ∀ i l, (σ i l).IsHomogeneous d)
    (c : ℂ) (y : AuxStruct22 N) (i : Fin R) : mvpolyComplexEvalDef_28 σ i (c • y) = c ^ d • mvpolyComplexEvalDef_28 σ i y := by
  funext l
  simp [mvpolyComplexEvalDef_28, eval_eq_lem_43 (hσ i l)]

private def mvpolyComplexDef (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : AuxStruct22 N) : ℝ :=
  aux_decl_566 (aux_decl_650 fun a => mvpolyComplexEvalDef_28 σ (μ a) y) (aux_sym_343 (mvpolyMatrixDetDef_3 σ μ) y *ᵥ W)

private def mvpolyMatrixComplexDef_3 (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) {S : ℕ}
    (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y : AuxStruct22 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (aux_sym_343 (mvpolyMatrixDetDef_3 ρ μ) y * matrixComplexDef_36 (fun a => mvpolyComplexEvalDef_28 σ (ν a) y))ᴴ *
    matrixComplexDef_190 (aux_decl_650 fun a => mvpolyComplexEvalDef_28 ρ (μ a) y) *
      (aux_sym_343 (mvpolyMatrixDetDef_3 ρ μ) y * matrixComplexDef_36 (fun a => mvpolyComplexEvalDef_28 σ (ν a) y))

private lemma complex_of_mvpoly_lem_6 (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    {S : ℕ} (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y V : AuxStruct22 N) :
    star V ⬝ᵥ mvpolyMatrixComplexDef_3 ρ μ σ ν y *ᵥ V = (mvpolyComplexDef ρ μ y (matrixComplexDef_36 (fun a => mvpolyComplexEvalDef_28 σ (ν a) y) *ᵥ V) : ℂ) := by
  rw [mvpolyMatrixComplexDef_3, eq_of_matrix_complex_lem_181, complex_eq_lem_395, mvpolyComplexDef,
    ← mulVec_mulVec]

private lemma norm_eq_of_complex_lem_17 (y V : AuxStruct22 N) (a : ℂ) : aux_decl_566 y (a • V) = ‖a‖ ^ 2 * aux_decl_566 y V := by
  simp only [aux_decl_566, aux_sym_1914, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma norm_eq_of_mvpoly_complex_lem_2 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : AuxStruct22 N) (a : ℂ) : mvpolyComplexDef σ μ y (a • W) = ‖a‖ ^ 2 * mvpolyComplexDef σ μ y W := by
  rw [mvpolyComplexDef, mulVec_smul, norm_eq_of_complex_lem_17, mvpolyComplexDef]

private lemma deriv_log_eq_of_submodule_lem (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {X : ℂ → AuxStruct22 N} {B : ℂ → Fin (n + 1) → AuxStruct22 M} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hB : AnalyticAt ℂ B z) (hli : LinearIndependent ℂ (B z))
    (hμ : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 σ (μ a) (X z))
    (h_step_26873 : ∀ᶠ t in 𝓝 z, ∀ a, mvpolyComplexEvalDef_28 σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t))) :
    aux_sym_3547 (fun t => Real.log (aux_decl_156 (B t))) z 1 = mvpolyComplexDef σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => mvpolyComplexEvalDef_28 σ (μ a) (X t)) z :=
    complex_analytic_of_mvpoly_lem_4 (fun a l => σ (μ a) l) hX
  rw [deriv_log_eq_of_lin_indep_lem hL hG hB hli, deriv_of_submodule_lin_indep_lem hG hB hB' hli hμ h_step_26873]
  have : (fun t => aux_decl_650 fun a => mvpolyComplexEvalDef_28 σ (μ a) (X t)) = fun t m => eval (X t) (mvpolyMatrixDetDef_3 σ μ m) :=
    funext fun t => (eval_eq_of_mvpoly_complex_lem_2 σ μ (X t)).symm
  rw [this, (deriv_eval_of_mvpoly_lem (mvpolyMatrixDetDef_3 σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

private lemma of_complex_lem_172 {C : Cone N n} {y V : AuxStruct22 N} (h : C.AuxNs410 y V) (a : ℂ) :
    C.AuxNs410 y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {ν : Fin (n + 1) → Fin R}

private lemma of_submodule_complex_lem_3
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyComplexEvalDef_28 σ i y))
    {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (i : Fin R) : C.AuxNs410 y (mvpolyComplexEvalDef_28 σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma aux_iff_lem_991 (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyComplexEvalDef_28 σ i y))
    {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hν : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 σ (ν a) y) (W : AuxStruct22 N) :
    W ∈ Submodule.span ℂ (Set.range fun a => mvpolyComplexEvalDef_28 σ (ν a) y) ↔ C.AuxNs410 y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => of_submodule_complex_lem_3 hs hy _, hν⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨ν a, rfl⟩

private lemma lin_indep_complex_exists_of_submodule_lem_2 (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyComplexEvalDef_28 σ i y))
    {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) : ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 σ (ν a) y := by
  obtain ⟨-, ⟨V, hV⟩, h_step_48141, -⟩ := (hC N n C).2.2 y hy
  have aux_sym_2720 : Submodule.span ℂ (Set.range fun i => mvpolyComplexEvalDef_28 σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → AuxStruct22 N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact h_step_48141 _ hV _ (of_submodule_complex_lem_3 hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, h_step_9659, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => mvpolyComplexEvalDef_28 σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [h_step_9659, aux_sym_2720, h2] at h1
    simpa using h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma deriv_of_complex_eventually_lem_3 {X : ℂ → AuxStruct22 N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (h_step_31441 : ∀ᶠ t in 𝓝 z, X t ∈ C.aux_sym_8060) : C.AuxNs410 (X z) (deriv X z) := by
  intro j
  have h1 := deriv_eval_of_mvpoly_lem_2 (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := h_step_31441.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

private lemma aux_lem_32638 (hC : complexDef_582) {y W : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hW : C.AuxNs410 y W) :
    ∃ X : ℂ → AuxStruct22 N, AnalyticAt ℂ X 0 ∧ X 0 = y ∧ deriv X 0 = W ∧ ∀ᶠ t in 𝓝 0, X t ∈ C.aux_sym_8060 := by
  obtain ⟨-, ⟨V, hV⟩, h_step_48141, h_step_34581, -⟩ := (hC N n C).2.2 y hy
  obtain ⟨χ, h_step_48452, h_step_31635, h_step_22772⟩ := h_step_34581 V hV
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_step_48141 _ hV W hW)
  set b : AuxStruct22 n := fun j => c j.succ
  have h_step_30991 : χ 0 = y := by simpa [complexDerivDef_41] using congrFun h_step_31635 0
  have hb : b = ∑ j, b j • aux_decl_1015 j := by
    ext i
    simp [aux_decl_1015, Pi.single_apply]
  have aux_sym_2511 : fderiv ℂ χ 0 b = ∑ j, c j.succ • V j := by
    conv_lhs => rw [hb]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simpa [complexDerivDef_41] using congrFun h_step_31635 j.succ
  have h1 : HasDerivAt (fun t : ℂ => 1 + t * c 0) (c 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (c 0)).const_add 1
  have h2 : HasDerivAt (fun t : ℂ => t • b) ((1 : ℂ) • b) 0 := (hasDerivAt_id (0 : ℂ)).smul_const b
  have h3 : HasDerivAt (fun t : ℂ => χ (t • b)) (fderiv ℂ χ 0 ((1 : ℂ) • b)) 0 :=
    h_step_48452.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
  have ht : Tendsto (fun t : ℂ => t • b) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℂ => t • b := by fun_prop
    simpa using hcont.tendsto 0
  have aux_sym_8036 : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t * c 0 ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp)
  refine ⟨fun t => (1 + t * c 0) • χ (t • b), ?_, by simp [h_step_30991], ?_, ?_⟩
  · exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).smul
      (h_step_48452.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp))
  · have h4 : HasDerivAt (fun t : ℂ => (1 + t * c 0) • χ (t • b)) _ 0 := h1.smul h3
    rw [h4.deriv, ← hc, Fin.sum_univ_succ]
    simp [h_step_30991, aux_sym_2511, b, add_comm]
  · filter_upwards [ht.eventually h_step_22772, aux_sym_8036] with t h1 h2
    exact (((hC N n C).2.2 _ h1.1).1 _ h2).1

private lemma of_submodule_lin_indep_lem (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyComplexEvalDef_28 σ i y))
    {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hν : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 σ (ν a) y) (V : AuxStruct22 N) :
    C.AuxNs410 y (matrixComplexDef_36 (fun a => mvpolyComplexEvalDef_28 σ (ν a) y) *ᵥ V) :=
  (aux_iff_lem_991 hC hs hy hν _).1 (submodule_complex_mem_lem_9 _ V)

private lemma eq_of_submodule_lin_indep_lem_4 (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyComplexEvalDef_28 σ i y))
    {y W : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hν : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 σ (ν a) y) (hW : C.AuxNs410 y W) :
    matrixComplexDef_36 (fun a => mvpolyComplexEvalDef_28 σ (ν a) y) *ᵥ W = W :=
  eq_of_submodule_lin_indep_lem hν ((aux_iff_lem_991 hC hs hy hν W).2 hW)

private lemma eq_of_submodule_lin_indep_lem_3 (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyComplexEvalDef_28 σ i y))
    {ν' : Fin (n + 1) → Fin R} {y y' : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hy' : y' ∈ C.aux_sym_8060)
    (hν : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 σ (ν a) y) (hν' : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 σ (ν' a) y')
    (h : ∀ W, C.AuxNs410 y W ↔ C.AuxNs410 y' W) :
    matrixComplexDef_36 (fun a => mvpolyComplexEvalDef_28 σ (ν a) y) = matrixComplexDef_36 (fun a => mvpolyComplexEvalDef_28 σ (ν' a) y') :=
  eq_of_submodule_lin_indep_lem_10 hν hν' (Submodule.ext fun W => by rw [aux_iff_lem_991 hC hs hy hν, aux_iff_lem_991 hC hs hy' hν', h])

end Cone

section Pair

variable {C : Pair N n}

private lemma finrank_submodule_eq_lem_7 {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => mvpolyComplexEvalDef_28 C.value i y)) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma lin_indep_complex_exists_lem {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    ∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 C.value (μ a) y := by
  obtain ⟨κ, a, ha, h_step_9659, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => mvpolyComplexEvalDef_28 C.value i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    rw [h_step_9659, finrank_submodule_eq_lem_7 hy] at h1
    exact h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma submodule_complex_mem_of_lin_indep_lem {y : AuxStruct22 N} {μ : Fin (n + 1) → Fin C.R} (hy : y ∈ C.aux_sym_8060)
    (hμ : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 C.value (μ a) y) (i : Fin C.R) :
    mvpolyComplexEvalDef_28 C.value i y ∈ Submodule.span ℂ (Set.range fun a => mvpolyComplexEvalDef_28 C.value (μ a) y) := by
  have hle : Submodule.span ℂ (Set.range fun a => mvpolyComplexEvalDef_28 C.value (μ a) y) ≤
      Submodule.span ℂ (Set.range fun i => mvpolyComplexEvalDef_28 C.value i y) :=
    Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨μ a, rfl⟩)
  rw [Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hμ, finrank_submodule_eq_lem_7 hy, Fintype.card_fin])]
  exact Submodule.subset_span ⟨i, rfl⟩

private lemma submodule_complex_mem_lem_13 (hP : auxDef_3803) {y : AuxStruct22 N} {c : Fin n → AuxStruct22 C.R}
    (hc : C.AuxNs146 y c) (i : Fin C.R) : mvpolyComplexEvalDef_28 C.value i y ∈ Submodule.span ℂ (Set.range (C.aux_sym_77 y c)) := by
  obtain ⟨a₀, a, h, -⟩ := ((hP N n C y hc.1).2.1 c hc).1 (Pi.single i 1)
  have aux_sym_10077 : aux_decl_119 C.value y (Pi.single i 1) = mvpolyComplexEvalDef_28 C.value i y := by
    funext l
    simp [aux_decl_119, mvpolyComplexEvalDef_28, Pi.single_apply]
  rw [← aux_sym_10077, h]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
  simp [Pair.aux_sym_77]

private lemma complex_analytic_of_mvpoly_lem_5 (p : MvPolynomial (Fin N) ℂ) {X : ℂ → AuxStruct22 N} {z : ℂ}
    (hX : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun t => eval (X t) p) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hX.eventually_analyticAt] with s hs
  exact (deriv_eval_of_mvpoly_lem_2 p hs.differentiableAt.hasDerivAt).differentiableAt

private lemma complex_analytic_lem_60 {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun t => C.aux_sym_77 (X t) (c t)) z := by
  rw [analyticAt_pi_iff]
  intro a
  rw [analyticAt_pi_iff]
  intro l
  cases a using Fin.cases with
  | zero => simpa [Pair.aux_sym_77] using complex_analytic_of_mvpoly_lem_5 (C.euler l) hX
  | succ j =>
    simp only [Pair.aux_sym_77, Fin.cons_succ, aux_decl_119]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (complex_analytic_of_mvpoly_lem_5 _ hX)

private lemma eq_of_lin_indep_complex_lem_3 (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) (hC : complexDef_582) {μ μ' : Fin (n + 1) → Fin C.R}
    {y W : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hμ : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 C.value (μ a) y)
    (hμ' : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 C.value (μ' a) y) (hW : C.AuxNs410 y W) :
    mvpolyComplexDef C.value μ y W = mvpolyComplexDef C.value μ' y W := by
  obtain ⟨X, hX, h_step_54353, h_step_37235, h_step_55233⟩ := aux_lem_32638 hC hy hW
  subst h_step_54353 h_step_37235
  have hB : AnalyticAt ℂ (fun t a => mvpolyComplexEvalDef_28 C.value (μ a) (X t)) 0 :=
    complex_analytic_of_mvpoly_lem_4 (fun a l => C.value (μ a) l) hX
  have aux_sym_398 : ∀ᶠ t in 𝓝 0, X t ∈ C.aux_sym_8060 ∧ LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 C.value (μ a) (X t) :=
    h_step_55233.and (hX.continuousAt.tendsto.eventually (lin_indep_complex_of_mvpoly_lem_2 hG hμ))
  rw [← deriv_log_eq_of_submodule_lem hL hG hX hB hμ hμ (aux_sym_398.mono fun t ht a => submodule_complex_mem_of_lin_indep_lem ht.1 ht.2 _),
    ← deriv_log_eq_of_submodule_lem hL hG hX hB hμ hμ' (aux_sym_398.mono fun t ht a => submodule_complex_mem_of_lin_indep_lem ht.1 ht.2 _)]

private lemma eq_of_lin_indep_complex_lem_4 (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) (hC : complexDef_582) {μ ν : Fin (n + 1) → Fin C.R}
    {y W : AuxStruct22 N} {c : ℂ} (hy : y ∈ C.aux_sym_8060) (hμ : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 C.value (ν a) (c • y)) (hW : C.AuxNs410 y W) :
    mvpolyComplexDef C.value μ y W = mvpolyComplexDef C.value ν (c • y) (c • W) := by
  obtain ⟨X, hX, h_step_54353, h_step_37235, h_step_55233⟩ := aux_lem_32638 hC hy hW
  subst h_step_54353 h_step_37235
  have hB : AnalyticAt ℂ (fun t a => mvpolyComplexEvalDef_28 C.value (μ a) (X t)) 0 :=
    complex_analytic_of_mvpoly_lem_4 (fun a l => C.value (μ a) l) hX
  have aux_sym_398 : ∀ᶠ t in 𝓝 0, X t ∈ C.aux_sym_8060 ∧ LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 C.value (μ a) (X t) :=
    h_step_55233.and (hX.continuousAt.tendsto.eventually (lin_indep_complex_of_mvpoly_lem_2 hG hμ))
  have e1 := deriv_log_eq_of_submodule_lem hL hG hX hB hμ hμ (aux_sym_398.mono fun t ht a => submodule_complex_mem_of_lin_indep_lem ht.1 ht.2 _)
  have e2 := deriv_log_eq_of_submodule_lem (X := fun t => c • X t) (μ := ν) hL hG (hX.const_smul (c := c)) hB hμ hν
    (aux_sym_398.mono fun t ht a => by
      rw [eq_of_mvpoly_complex_lem_5 C.degrees.2.1]
      exact Submodule.smul_mem _ _ (submodule_complex_mem_of_lin_indep_lem ht.1 ht.2 _))
  rw [← deriv_const_smul c hX.differentiableAt]
  exact e1.symm.trans e2

private lemma eq_zero_of_lin_indep_complex_lem_4 (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) {μ : Fin (n + 1) → Fin C.R} {y : AuxStruct22 N}
    (hμ : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 C.value (μ a) y) : mvpolyComplexDef C.value μ y y = 0 := by
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have hX : AnalyticAt ℂ (fun t : ℂ => (1 + t) • y) 0 := (analyticAt_const.add analyticAt_id).smul analyticAt_const
  have hB : AnalyticAt ℂ (fun (_ : ℂ) a => mvpolyComplexEvalDef_28 C.value (μ a) y) 0 := analyticAt_const
  have hμ0 : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 C.value (μ a) ((1 + (0 : ℂ)) • y) := by
    rw [add_zero, one_smul]
    exact hμ
  have h_step_26873 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a, mvpolyComplexEvalDef_28 C.value (μ a) ((1 + t) • y) ∈
      Submodule.span ℂ (Set.range fun a => mvpolyComplexEvalDef_28 C.value (μ a) y) := Eventually.of_forall fun t a => by
    rw [eq_of_mvpoly_complex_lem_5 C.degrees.2.1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have e := deriv_log_eq_of_submodule_lem hL hG hX hB hμ hμ0 h_step_26873
  rw [hd.deriv] at e
  simpa [aux_sym_3547] using e.symm

end Pair

open Classical in
private def aux_sym_3533 (C : Pair N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.aux_sym_8060 ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 σ (ν a) y then
    mvpolyMatrixComplexDef_3 C.value h.2.1.choose σ h.2.2.choose y else 0

private lemma aux_eq_lem_16311 {C : Pair N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin C.R}
    {ν : Fin (n + 1) → Fin R} (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => mvpolyComplexEvalDef_28 σ i y))
    {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hμ : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 σ (ν a) y) : aux_sym_3533 C σ y = mvpolyMatrixComplexDef_3 C.value μ σ ν y := by
  have h : y ∈ C.aux_sym_8060 ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => mvpolyComplexEvalDef_28 σ (ν a) y := ⟨hy, ⟨μ, hμ⟩, ν, hν⟩
  rw [aux_sym_3533, dite_eq_left h]
  apply eq_of_matrix_complex_lem_65
  intro V
  rw [complex_of_mvpoly_lem_6, complex_of_mvpoly_lem_6,
    eq_of_submodule_lin_indep_lem_3 hC hs hy hy h.2.2.choose_spec hν fun _ => Iff.rfl,
    eq_of_lin_indep_complex_lem_3 hL hG hC hy h.2.1.choose_spec hμ (of_submodule_lin_indep_lem hC hs hy hν V)]

theorem aux_lem_12781 : AuxNs2117 := by
  intro hL hG hC hP N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C.toCone
  have h_step_22105 : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨aux_sym_3533 C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := lin_indep_complex_exists_lem hy₀
    obtain ⟨ν, hν⟩ := lin_indep_complex_exists_of_submodule_lem_2 hC hs hy₀
    have heq : aux_sym_3533 C σ =ᶠ[𝓝[C.aux_sym_8060] y₀] mvpolyMatrixComplexDef_3 C.value μ σ ν := by
      filter_upwards [self_mem_nhdsWithin, (lin_indep_complex_of_mvpoly_lem_2 hG hμ).filter_mono nhdsWithin_le_nhds,
        (lin_indep_complex_of_mvpoly_lem_2 hG hν).filter_mono nhdsWithin_le_nhds] with y hy h1 h2
      exact aux_eq_lem_16311 hL hG hC hs hy h1 h2
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (aux_eq_lem_16311 hL hG hC hs hy₀ hμ hν)
    have hF : Continuous fun y => fun a => mvpolyComplexEvalDef_28 σ (ν a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := continuous_of_lin_indep_complex_lem hF.continuousAt hν
    have aux_sym_5952 := (continuous_of_mvpoly_complex_lem_2 (mvpolyMatrixDetDef_3 C.value μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => matrixComplexDef_190 (aux_decl_650 fun a => mvpolyComplexEvalDef_28 C.value (μ a) y)) y₀ :=
      (continuous_lem_114 ((lin_indep_complex_iff_lem hG _).2 hμ)).comp
        (f := fun y => aux_decl_650 fun a => mvpolyComplexEvalDef_28 C.value (μ a) y) (continuous_of_mvpoly_complex_lem_6 C.value μ).continuousAt
    unfold mvpolyMatrixComplexDef_3
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := lin_indep_complex_exists_lem hy
    obtain ⟨ν, hν⟩ := lin_indep_complex_exists_of_submodule_lem_2 hC hs hy
    have hK := aux_eq_lem_16311 hL hG hC hs hy hμ hν
    have h_step_24011 : (mvpolyMatrixComplexDef_3 C.value μ σ ν y).PosSemidef :=
      (aux_lem_17631 hG ((lin_indep_complex_iff_lem hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨h_step_50883, ⟨V, hV⟩, -⟩ := (hC N n C.toCone).2.2 y hy
    refine ⟨by rw [hK]; exact h_step_24011, ?_, fun c hc => ?_⟩
    · have hyT : C.AuxNs410 y y := by simpa using hV.2.1 0
      rw [hK, h_step_22105, ← h_step_24011.dotProduct_mulVec_zero_iff, complex_of_mvpoly_lem_6,
        eq_of_submodule_lin_indep_lem_4 hC hs hy              hν hyT]
      simpa using eq_zero_of_lin_indep_complex_lem_4 hL hG hμ
    · obtain ⟨h_step_52055, htan⟩ := h_step_50883 c hc
      obtain ⟨μ', hμ'⟩ := lin_indep_complex_exists_lem h_step_52055
      obtain ⟨ν', hν'⟩ := lin_indep_complex_exists_of_submodule_lem_2 hC hs h_step_52055
      have hiff : ∀ W, C.AuxNs410 (c • y) W ↔ C.AuxNs410 y W := by
        intro W
        refine ⟨fun h => ?_, htan W⟩
        have h' := (((hC N n C.toCone).2.2 _ h_step_52055).1 c⁻¹ (inv_ne_zero hc)).2 W h
        simpa [smul_smul, inv_mul_cancel₀ hc] using h'
      rw [hK, aux_eq_lem_16311 hL hG hC hs h_step_52055 hμ' hν']
      have hm : mvpolyMatrixComplexDef_3 C.value μ σ ν y = (‖c‖ ^ 2 : ℝ) • mvpolyMatrixComplexDef_3 C.value μ' σ ν' (c • y) := by
        apply eq_of_matrix_complex_lem_65
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, complex_of_mvpoly_lem_6, complex_of_mvpoly_lem_6,
          eq_of_submodule_lin_indep_lem_3 hC hs h_step_52055 hy hν' hν hiff]
        have hT := of_submodule_lin_indep_lem hC hs hy hν W
        have key := eq_of_lin_indep_complex_lem_4 hL hG hC hy hμ hμ' (of_complex_lem_172 hT c⁻¹)
        rw [smul_inv_smul₀ hc, norm_eq_of_mvpoly_complex_lem_2] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X c z hX hc hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := lin_indep_complex_exists_lem hy
    obtain ⟨ν, hν⟩ := lin_indep_complex_exists_of_submodule_lem_2 hC hs hy
    rw [aux_sym_1413, aux_eq_lem_16311 hL hG hC hs hy hμ hν, h_step_22105, complex_of_mvpoly_lem_6, Complex.ofReal_re,
      eq_of_submodule_lin_indep_lem_4 hC hs hy hν (deriv_of_complex_eventually_lem_3 hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact deriv_log_eq_of_submodule_lem hL hG hX (complex_analytic_lem_60 hX hc) hF.self_of_nhds.2 hμ
      (hF.mono fun t ht _ => submodule_complex_mem_lem_13 hP ht _)

end aux_sym_5167.AuxNs5459.AuxNs376
