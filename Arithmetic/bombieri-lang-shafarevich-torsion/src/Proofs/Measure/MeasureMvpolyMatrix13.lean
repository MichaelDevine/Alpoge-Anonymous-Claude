import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureMvpolyMatrix22
import Proofs.Measure.MeasureMatrixDet5
import Proofs.Measure.MeasureMatrixDet4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459

open AuxNs3344.AuxNs2117.MeasureMvpolyNs20 AuxNs3344.AuxNs2117.MeasureMatrixNs17
  AuxNs3344.AuxNs2117.MeasureMatrixNs59 MvPolynomial

variable {N n R : ℕ}

private def field (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : AuxStruct22 N) : AuxStruct22 N :=
  fun l => eval y (σ i l)

private def mvpolyMatrixDetDef_3 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin N)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin N)).symm m b)).det

private lemma eval_eq_of_mvpoly_complex_lem_2 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : AuxStruct22 N) : (fun m => eval y (mvpolyMatrixDetDef_3 σ μ m)) = aux_decl_650 (fun a => field σ (μ a) y) := by
  funext m
  simp only [mvpolyMatrixDetDef_3, aux_decl_650, aux_sym_14, field]
  rw [RingHom.map_det]
  rfl

private def mvpolyComplexDef (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : AuxStruct22 N) : ℝ :=
  aux_decl_566 (aux_decl_650 fun a => field σ (μ a) y) (aux_sym_343 (mvpolyMatrixDetDef_3 σ μ) y *ᵥ W)

private def mvpolyMatrixComplexDef_3 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y : AuxStruct22 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (aux_sym_343 (mvpolyMatrixDetDef_3 σ μ) y * matrixComplexDef_36 (fun a => field σ (μ a) y))ᴴ *
    matrixComplexDef_190 (aux_decl_650 fun a => field σ (μ a) y) *
      (aux_sym_343 (mvpolyMatrixDetDef_3 σ μ) y * matrixComplexDef_36 (fun a => field σ (μ a) y))

private lemma complex_of_mvpoly_lem_6 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y V : AuxStruct22 N) : star V ⬝ᵥ mvpolyMatrixComplexDef_3 σ μ y *ᵥ V =
      (mvpolyComplexDef σ μ y (matrixComplexDef_36 (fun a => field σ (μ a) y) *ᵥ V) : ℂ) := by
  rw [mvpolyMatrixComplexDef_3, eq_of_matrix_complex_lem_181, complex_eq_lem_395, mvpolyComplexDef,
    ← mulVec_mulVec]

private lemma norm_eq_of_complex_lem_17 (y V : AuxStruct22 N) (a : ℂ) : aux_decl_566 y (a • V) = ‖a‖ ^ 2 * aux_decl_566 y V := by
  simp only [aux_decl_566, aux_sym_1914, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma norm_eq_of_mvpoly_complex_lem_2 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : AuxStruct22 N) (a : ℂ) : mvpolyComplexDef σ μ y (a • W) = ‖a‖ ^ 2 * mvpolyComplexDef σ μ y W := by
  rw [mvpolyComplexDef, mulVec_smul, norm_eq_of_complex_lem_17, mvpolyComplexDef]

private lemma of_complex_lem_172 {C : Cone N n} {y V : AuxStruct22 N} (h : C.AuxNs410 y V) (a : ℂ) :
    C.AuxNs410 y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ ν : Fin (n + 1) → Fin R}

private lemma of_submodule_complex_lem_4 (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (i : Fin R) : C.AuxNs410 y (field σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma aux_iff_lem_991 (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (W : AuxStruct22 N) :
    W ∈ Submodule.span ℂ (Set.range fun a => field σ (μ a) y) ↔ C.AuxNs410 y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => of_submodule_complex_lem_4 hs hy _, hμ⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨μ a, rfl⟩

private lemma lin_indep_complex_exists_of_submodule_lem (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) : ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := by
  obtain ⟨-, ⟨V, hV⟩, h_step_48141, -⟩ := (hC N n C).2.2 y hy
  have aux_sym_2720 : Submodule.span ℂ (Set.range fun i => field σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → AuxStruct22 N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact h_step_48141 _ hV _ (of_submodule_complex_lem_4 hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, h_step_9659, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => field σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [h_step_9659, aux_sym_2720, h2] at h1
    simpa using h1.symm
  refine ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, ?_⟩
  exact hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective

private lemma continuous_of_mvpoly_complex_lem (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => aux_decl_650 fun a => field σ (μ a) y := by
  have : (fun y => aux_decl_650 fun a => field σ (μ a) y) = fun y m => eval y (mvpolyMatrixDetDef_3 σ μ m) :=
    funext fun y => (eval_eq_of_mvpoly_complex_lem_2 σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma eventually_lem_5 (hG : sum_aux_7) {y : AuxStruct22 N} (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => field σ (μ a) x :=
  ((continuous_of_mvpoly_complex_lem σ μ).continuousAt.eventually_ne ((lin_indep_complex_iff_lem hG _).2 hμ)).mono
    fun _ hx => (lin_indep_complex_iff_lem hG _).1 hx

private lemma deriv_of_complex_eventually_lem_3 {X : ℂ → AuxStruct22 N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (h_step_31441 : ∀ᶠ t in 𝓝 z, X t ∈ C.aux_sym_8060) : C.AuxNs410 (X z) (deriv X z) := by
  intro j
  have h1 := deriv_eval_of_mvpoly_lem_2 (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := h_step_31441.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

private lemma eventually_nhds_of_complex_lem_3 (hG : sum_aux_7)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → AuxStruct22 N} {z : ℂ} (hX : ContinuousAt X z) (h_step_31441 : ∀ᶠ t in 𝓝 z, X t ∈ C.aux_sym_8060)
    (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    ∀ᶠ t in 𝓝 z, C.AuxNs564 (X t) (fun a => field σ (μ a) (X t)) := by
  filter_upwards [h_step_31441, hX.tendsto.eventually (eventually_lem_5 hG hμ)] with t ht aux_sym_6589
  exact ⟨ht, fun a => of_submodule_complex_lem_4 hs ht _, aux_sym_6589⟩

private lemma deriv_log_eq_of_submodule_lem (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → AuxStruct22 N} {B : ℂ → Fin (n + 1) → AuxStruct22 N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z)
    (hF : ∀ᶠ t in 𝓝 z, C.AuxNs564 (X t) (B t)) (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    aux_sym_3547 (fun t => Real.log (aux_decl_156 (B t))) z 1 = mvpolyComplexDef σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => field σ (μ a) (X t)) z :=
    complex_analytic_of_mvpoly_lem_4 (fun a l => σ (μ a) l) hX
  have h_step_26873 : ∀ᶠ t in 𝓝 z, ∀ a, field σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t)) :=
    hF.mono fun t ht a => ((hC N n C).2.2 (X t) ht.1).2.2.1 (B t) ht _ (of_submodule_complex_lem_4 hs ht.1 _)
  rw [deriv_log_eq_of_lin_indep_lem hL hG hB hF.self_of_nhds.2.2,
    deriv_of_submodule_lin_indep_lem hG hB hB' hF.self_of_nhds.2.2 hμ h_step_26873]
  have : (fun t => aux_decl_650 fun a => field σ (μ a) (X t)) = fun t m => eval (X t) (mvpolyMatrixDetDef_3 σ μ m) :=
    funext fun t => (eval_eq_of_mvpoly_complex_lem_2 σ μ (X t)).symm
  rw [this, (deriv_eval_of_mvpoly_lem (mvpolyMatrixDetDef_3 σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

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

private lemma eq_of_lin_indep_complex_lem_3 (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y) (hW : C.AuxNs410 y W) :
    mvpolyComplexDef σ μ y W = mvpolyComplexDef σ ν y W := by
  obtain ⟨X, hX, h_step_54353, h_step_37235, h_step_55233⟩ := aux_lem_32638 hC hy hW
  subst h_step_54353 h_step_37235
  have hF := eventually_nhds_of_complex_lem_3 hG hs hX.continuousAt h_step_55233 hμ
  rw [← deriv_log_eq_of_submodule_lem hL hG hC hs hX (complex_analytic_of_mvpoly_lem_4 (fun a l => σ (μ a) l) hX) hF hμ,
    ← deriv_log_eq_of_submodule_lem hL hG hC hs hX (complex_analytic_of_mvpoly_lem_4 (fun a l => σ (μ a) l) hX) hF hν]

private lemma eq_of_lin_indep_complex_lem_4 (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : AuxStruct22 N} {c : ℂ} (hc : c ≠ 0) (hy : y ∈ C.aux_sym_8060) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) (c • y)) (hW : C.AuxNs410 y W) :
    mvpolyComplexDef σ μ y W = mvpolyComplexDef σ ν (c • y) (c • W) := by
  obtain ⟨X, hX, h_step_54353, h_step_37235, h_step_55233⟩ := aux_lem_32638 hC hy hW
  subst h_step_54353 h_step_37235
  have hF := eventually_nhds_of_complex_lem_3 hG hs hX.continuousAt h_step_55233 hμ
  have hB := complex_analytic_of_mvpoly_lem_4 (fun a l => σ (μ a) l) hX
  have hF' : ∀ᶠ t in 𝓝 0, C.AuxNs564 (c • X t) (fun a => field σ (μ a) (X t)) := by
    filter_upwards [hF] with t ht
    have h := ((hC N n C).2.2 (X t) ht.1).1 c hc
    exact ⟨h.1, fun a => h.2 _ (ht.2.1 a), ht.2.2⟩
  have h_step_31711 : AnalyticAt ℂ (fun t => c • X t) 0 := hX.const_smul (c := c)
  have e := deriv_log_eq_of_submodule_lem (X := fun t => c • X t) (B := fun t a => field σ (μ a) (X t)) (μ := ν) hL hG hC hs
    h_step_31711 hB hF' hν
  rw [← deriv_const_smul c hX.differentiableAt]
  exact (deriv_log_eq_of_submodule_lem (B := fun t a => field σ (μ a) (X t)) hL hG hC hs hX hB hF hμ).symm.trans e

private lemma eq_zero_of_lin_indep_complex_lem_4 (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    mvpolyComplexDef σ μ y y = 0 := by
  have aux_sym_8036 : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) (by simp)
  have hF : ∀ᶠ t in 𝓝 (0 : ℂ), C.AuxNs564 ((1 + t) • y) (fun a => field σ (μ a) y) := by
    filter_upwards [aux_sym_8036] with t ht
    have h := ((hC N n C).2.2 y hy).1 _ ht
    exact ⟨h.1, fun a => h.2 _ (of_submodule_complex_lem_4 hs hy _), hμ⟩
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have e := deriv_log_eq_of_submodule_lem hL hG hC hs (X := fun t : ℂ => (1 + t) • y) (by fun_prop) analyticAt_const hF
    (by simpa using hμ)
  rw [hd.deriv] at e
  simpa [aux_sym_3547] using e.symm

private lemma of_submodule_lin_indep_lem (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (V : AuxStruct22 N) :
    C.AuxNs410 y (matrixComplexDef_36 (fun a => field σ (μ a) y) *ᵥ V) :=
  (aux_iff_lem_991 hC hs hy hμ _).1 (submodule_complex_mem_lem_9 _ V)

private lemma eq_of_submodule_lin_indep_lem_4 (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (hW : C.AuxNs410 y W) :
    matrixComplexDef_36 (fun a => field σ (μ a) y) *ᵥ W = W :=
  eq_of_submodule_lin_indep_lem hμ ((aux_iff_lem_991 hC hs hy hμ W).2 hW)

private lemma eq_of_submodule_lin_indep_lem_9 (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y y' : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hy' : y' ∈ C.aux_sym_8060) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y') (h : ∀ W, C.AuxNs410 y W ↔ C.AuxNs410 y' W) :
    matrixComplexDef_36 (fun a => field σ (μ a) y) = matrixComplexDef_36 (fun a => field σ (ν a) y') :=
  eq_of_submodule_lin_indep_lem_10 hμ hν (Submodule.ext fun W => by rw [aux_iff_lem_991 hC hs hy hμ, aux_iff_lem_991 hC hs hy' hν, h])

end Cone

open Classical in
private def aux_sym_3533 (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.aux_sym_8060 ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y then
    mvpolyMatrixComplexDef_3 σ h.2.choose y else 0

private lemma aux_eq_lem_16311 {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin R}
    (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) (hC : complexDef_582)
    (hs : ∀ y ∈ C.aux_sym_8060, ∀ V, C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    aux_sym_3533 C σ y = mvpolyMatrixComplexDef_3 σ μ y := by
  have h : y ∈ C.aux_sym_8060 ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := ⟨hy, μ, hμ⟩
  unfold aux_sym_3533
  split_ifs
  have hν := h.2.choose_spec
  apply eq_of_matrix_complex_lem_65
  intro V
  rw [complex_of_mvpoly_lem_6, complex_of_mvpoly_lem_6, eq_of_submodule_lin_indep_lem_9 hC hs hy hy hν hμ fun _ => Iff.rfl,
    eq_of_lin_indep_complex_lem_3 hL hG hC hs hy hν hμ (of_submodule_lin_indep_lem hC hs hy hμ V)]

theorem aux_lem_12781 : AuxNs2117 := by
  intro hL hG hC N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C
  have h_step_22105 : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨aux_sym_3533 C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := lin_indep_complex_exists_of_submodule_lem hC hs hy₀
    have heq : aux_sym_3533 C σ =ᶠ[𝓝[C.aux_sym_8060] y₀] mvpolyMatrixComplexDef_3 σ μ := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lem_5 hG hμ).filter_mono nhdsWithin_le_nhds] with y hy aux_sym_6589
      exact aux_eq_lem_16311 hL hG hC hs hy aux_sym_6589
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (aux_eq_lem_16311 hL hG hC hs hy₀ hμ)
    have hF : Continuous fun y => fun a => field σ (μ a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := continuous_of_lin_indep_complex_lem hF.continuousAt hμ
    have aux_sym_5952 := (continuous_of_mvpoly_complex_lem_2 (mvpolyMatrixDetDef_3 σ μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => matrixComplexDef_190 (aux_decl_650 fun a => field σ (μ a) y)) y₀ :=
      (continuous_lem_114 ((lin_indep_complex_iff_lem hG _).2 hμ)).comp
        (f := fun y => aux_decl_650 fun a => field σ (μ a) y) (continuous_of_mvpoly_complex_lem σ μ).continuousAt
    unfold mvpolyMatrixComplexDef_3
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := lin_indep_complex_exists_of_submodule_lem hC hs hy
    have hK := aux_eq_lem_16311 hL hG hC hs hy hμ
    have h_step_24011 : (mvpolyMatrixComplexDef_3 σ μ y).PosSemidef :=
      (aux_lem_17631 hG ((lin_indep_complex_iff_lem hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨h_step_50883, ⟨V, hV⟩, -⟩ := (hC N n C).2.2 y hy
    refine ⟨by rw [hK]; exact h_step_24011, ?_, fun c hc => ?_⟩
    · have hyT : C.AuxNs410 y y := by simpa using hV.2.1 0
      rw [hK, h_step_22105, ← h_step_24011.dotProduct_mulVec_zero_iff, complex_of_mvpoly_lem_6,
        eq_of_submodule_lin_indep_lem_4 hC hs hy              hμ hyT]
      simpa using eq_zero_of_lin_indep_complex_lem_4 hL hG hC    hs hy hμ
    · obtain ⟨h_step_52055, htan⟩ := h_step_50883 c hc
      obtain ⟨ν, hν⟩ := lin_indep_complex_exists_of_submodule_lem hC hs h_step_52055
      have hiff : ∀ W, C.AuxNs410 (c • y) W ↔ C.AuxNs410 y W := fun W =>
        ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using ((hC N n C).2.2 _ h_step_52055).1 c⁻¹ (inv_ne_zero hc) |>.2 W h,
          htan W⟩
      rw [hK, aux_eq_lem_16311 hL hG hC hs h_step_52055 hν]
      have hm : mvpolyMatrixComplexDef_3 σ μ y = (‖c‖ ^ 2 : ℝ) • mvpolyMatrixComplexDef_3 σ ν (c • y) := by
        apply eq_of_matrix_complex_lem_65
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, complex_of_mvpoly_lem_6, complex_of_mvpoly_lem_6,
          eq_of_submodule_lin_indep_lem_9 hC hs h_step_52055 hy hν hμ hiff]
        have hT := of_submodule_lin_indep_lem hC hs hy hμ W
        have key := eq_of_lin_indep_complex_lem_4 hL hG hC hs hc hy hμ hν (of_complex_lem_172 hT c⁻¹)
        rw [smul_inv_smul₀ hc, norm_eq_of_mvpoly_complex_lem_2] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X B z hX hB hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := lin_indep_complex_exists_of_submodule_lem hC hs hy
    rw [aux_sym_1413, aux_eq_lem_16311 hL hG hC hs hy hμ, h_step_22105, complex_of_mvpoly_lem_6, Complex.ofReal_re,
      eq_of_submodule_lin_indep_lem_4 hC hs hy hμ (deriv_of_complex_eventually_lem_3 hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact deriv_log_eq_of_submodule_lem hL hG hC hs hX hB hF hμ

end aux_sym_5167.AuxNs5459
