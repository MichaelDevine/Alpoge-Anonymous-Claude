import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix21

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

private lemma of_matrix_lem_294 {m n : Type} (M : Matrix m n ℝ) (s : Set ℂ) : matrixDef_329 ℝ (fun _ => M) s :=
  fun _ _ _ _ => analyticAt_const

private lemma eq_zero_of_matrix_lem_41 {m n : Type} (M : Matrix m n ℝ) (z v : ℂ) : aux_sym_1133 ℝ (fun _ => M) z v = 0 := by
  ext i j
  simp [aux_sym_1133]

private lemma eq_of_matrix_complex_lem_258 {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    aux_sym_1133 ℝ f z (-v) = -aux_sym_1133 ℝ f z v := by
  ext i j
  simp [aux_sym_1133]

private lemma eq_of_matrix_complex_lem_120 {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    aux_sym_1133 ℝ (fun y => -f y) z v = -aux_sym_1133 ℝ f z v := by
  ext i j
  simp [aux_sym_1133, Matrix.neg_apply, fderiv_fun_neg]

private lemma trace_deriv_eq_of_matrix_lem {p : Type} [Fintype p] {M : ℂ → Matrix p p ℝ} {z : ℂ} (h : matrixDef_329 ℝ M {z}) (v : ℂ) :
    fderiv ℝ (fun y => (M y).trace) z v = (aux_sym_1133 ℝ M z v).trace := by
  have hd : ∀ i ∈ (Finset.univ : Finset p), DifferentiableAt ℝ (fun y => M y i i) z :=
    fun i _ => (h i i z (Set.mem_singleton z)).differentiableAt
  simp only [Matrix.trace, Matrix.diag]
  rw [fderiv_fun_sum (A := fun i y => M y i i) hd]
  simp [aux_sym_1133]

private lemma of_matrix_lem_326 {p r : Type} [Fintype p] [Fintype r] {H : Matrix p p ℝ} (B : Matrix p r ℝ) (hH : H.PosDef)
    (hB : Function.Injective B.mulVec) : (Bᵀ * H * B).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same hB

private lemma eq_of_matrix_complex_lem_195 {p r : Type} [Fintype p] (aux_sym_8118 : aux_sym_4540) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : matrixDef_329 ℝ H {z}) : matrixDef_329 ℝ (fun y => Bᵀ * H y * B) {z} ∧
      ∀ v, aux_sym_1133 ℝ (fun y => Bᵀ * H y * B) z v = Bᵀ * aux_sym_1133 ℝ H z v * B := by
  obtain ⟨h1, -, -⟩ := aux_sym_8118 ℝ ℂ {z}
  obtain ⟨a1, d1⟩ := h1 r p p (fun _ => Bᵀ) H (of_matrix_lem_294 _ _) hH
  obtain ⟨a2, d2⟩ := h1 r p r (fun y => Bᵀ * H y) (fun _ => B) a1 (of_matrix_lem_294 _ _)
  refine ⟨a2, fun v => ?_⟩
  rw [d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v, eq_zero_of_matrix_lem_41, eq_zero_of_matrix_lem_41]
  simp

private lemma of_matrix_det_lem_23 {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (aux_sym_8118 : aux_sym_4540) (aux_sym_3777 : aux_sym_9513) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : matrixDef_329 ℝ H {z}) (aux_sym_6395 : (Bᵀ * H z * B).det ≠ 0) :
    matrixDef_329 ℝ (fun y => aux_sym_3763 (H y) B) {z} ∧ ∀ v, aux_sym_1133 ℝ (fun y => aux_sym_3763 (H y) B) z v =
      B * (Bᵀ * H z * B)⁻¹ * Bᵀ * aux_sym_1133 ℝ H z v * (1 - aux_sym_3763 (H z) B) := by
  obtain ⟨h1, -, h3⟩ := aux_sym_8118 ℝ ℂ {z}
  obtain ⟨aG, aux_sym_3888⟩ := eq_of_matrix_complex_lem_195 aux_sym_8118 B hH
  have h_step_17214 : matrixDef_329 ℝ (fun y => (Bᵀ * H y * B)⁻¹) {z} :=
    (h3 r _ aG).2.2 fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact aux_sym_6395
  obtain ⟨a1, d1⟩ := h1 p r r (fun _ => B) _ (of_matrix_lem_294 _ _) h_step_17214
  obtain ⟨a2, d2⟩ := h1 p r p _ (fun _ => Bᵀ) a1 (of_matrix_lem_294 _ _)
  obtain ⟨a3, d3⟩ := h1 p p p _ H a2 hH
  refine ⟨a3, fun v => ?_⟩
  have h_step_40533 := (aux_sym_3777 ℝ ℂ r (fun y => Bᵀ * H y * B) z v aG aux_sym_6395).1
  show aux_sym_1133 ℝ (fun y => B * (Bᵀ * H y * B)⁻¹ * Bᵀ * H y) z v = _
  rw [d3 z (Set.mem_singleton z) v, d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v,
    eq_zero_of_matrix_lem_41, eq_zero_of_matrix_lem_41, h_step_40533, aux_sym_3888]
  simp only [aux_sym_3763, Matrix.mul_sub, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

private lemma trace_deriv_eq_of_matrix_lem_2 {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (aux_sym_8118 : aux_sym_4540) (aux_sym_3777 : aux_sym_9513) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : matrixDef_329 ℝ H {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, aux_sym_1133 ℝ H z w = H z * aux_sym_1133 ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => matrixDetLogDef_2 (H u) B) z w = (aux_sym_3763 (H z) B * aux_sym_1133 ℝ K z (I * w)).trace := by
  obtain ⟨-, -, h3⟩ := aux_sym_8118 ℝ ℂ {z}
  obtain ⟨aG, aux_sym_3888⟩ := eq_of_matrix_complex_lem_195 aux_sym_8118 B hH
  have h_step_21006 := (of_matrix_lem_326 B hpos hB).det_pos
  have hdiff : DifferentiableAt ℝ (fun y => (Bᵀ * H y * B).det) z :=
    ((h3 r _ aG).1 z (Set.mem_singleton z)).differentiableAt
  have aux_sym_5417 := (hdiff.hasFDerivAt.log h_step_21006.ne').fderiv
  simp only [matrixDetLogDef_2]
  rw [aux_sym_5417, FunLike.coe_smul, Pi.smul_apply, (aux_sym_3777 ℝ ℂ r _ z w aG h_step_21006.ne').2, aux_sym_3888, hHK, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ h_step_21006.ne', one_mul]
  set A := aux_sym_1133 ℝ K z (I * w)
  rw [show (Bᵀ * H z * B)⁻¹ * (Bᵀ * (H z * A) * B) = ((Bᵀ * H z * B)⁻¹ * Bᵀ * H z * A) * B by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [aux_sym_3763, Matrix.mul_assoc]

private lemma trace_deriv_of_matrix_lem {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (aux_sym_8118 : aux_sym_4540) (aux_sym_3777 : aux_sym_9513) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : matrixDef_329 ℝ H {z}) (hK : matrixDef_329 ℝ K {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, aux_sym_1133 ℝ H z w = H z * aux_sym_1133 ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => (aux_sym_3763 (H u) B * aux_sym_1133 ℝ K u (I * w)).trace) z w =
      (aux_sym_3763 (H z) B * aux_sym_1133 ℝ K z (I * w) * (1 - aux_sym_3763 (H z) B) * aux_sym_1133 ℝ K z (I * w)).trace +
      (aux_sym_3763 (H z) B * aux_sym_1133 ℝ (fun u => aux_sym_1133 ℝ K u (I * w)) z w).trace := by
  obtain ⟨h1, h2, -⟩ := aux_sym_8118 ℝ ℂ {z}
  have aux_sym_6395 := (of_matrix_lem_326 B hpos hB).det_pos.ne'
  obtain ⟨aux_sym_7430, aux_sym_2935⟩ := of_matrix_det_lem_23 aux_sym_8118 aux_sym_3777 B hH aux_sym_6395
  have aux_sym_5130 := (h2 p p K hK (I * w)).1
  obtain ⟨aux_sym_2996, h_step_1946⟩ := h1 p p p _ _ aux_sym_7430 aux_sym_5130
  rw [trace_deriv_eq_of_matrix_lem aux_sym_2996, h_step_1946 z (Set.mem_singleton z), aux_sym_2935, hHK, Matrix.trace_add]
  congr 1
  simp only [aux_sym_3763, Matrix.mul_assoc]

private lemma of_matrix_complex_lem_99 {p : Type} {H : ℂ → Matrix p p ℝ} {z : ℂ} (h : ∀ᶠ u in 𝓝 z, (H u).PosDef) (v : ℂ) :
    (aux_sym_1133 ℝ H z v).IsSymm := by
  have hs : ∀ i j, (fun y => H y j i) =ᶠ[𝓝 z] fun y => H y i j := fun i j =>
    h.mono fun u hu => by simpa using hu.isHermitian.apply i j
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [aux_sym_1133, Matrix.of_apply]
  rw [(hs i j).fderiv_eq]

theorem aux_lem_31613 : aux_decl_687 := by
  intro aux_sym_8118 aux_sym_3777 h_step_14965 p r _ _ _ _ H K B u0 hH hK aux_sym_398 hB
  have aux_sym_6737 : ∀ {F : ℂ → Matrix p p ℝ}, matrixDef_329 ℝ F {u0} → ∀ᶠ u in 𝓝 u0, matrixDef_329 ℝ F {u} := by
    intro F hF
    have h : ∀ i j, ∀ᶠ u in 𝓝 u0, AnalyticAt ℝ (fun x => F x i j) u := fun i j =>
      (hF i j u0 (Set.mem_singleton u0)).eventually_analyticAt
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)] with u hu
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact hu i j
  have h_step_33668 := (aux_sym_6737 hH).and aux_sym_398
  have hφ : ∀ w, (fun u => fderiv ℝ (fun u => matrixDetLogDef_2 (H u) B) u w) =ᶠ[𝓝 u0]
      fun u => (aux_sym_3763 (H u) B * aux_sym_1133 ℝ K u (I * w)).trace := fun w =>
    h_step_33668.mono fun u hu => trace_deriv_eq_of_matrix_lem_2 aux_sym_8118 aux_sym_3777 B hu.1 hu.2.1 hu.2.2 hB w
  have h_step_39270 : (H u0).PosDef := aux_sym_398.self_of_nhds.1
  have h_step_45284 := aux_sym_398.self_of_nhds.2
  have h_step_6366 : ∀ w, fderiv ℝ (fun z => fderiv ℝ (fun u => matrixDetLogDef_2 (H u) B) z w) u0 w =
      (aux_sym_3763 (H u0) B * aux_sym_1133 ℝ K u0 (I * w) * (1 - aux_sym_3763 (H u0) B) * aux_sym_1133 ℝ K u0 (I * w)).trace +
      (aux_sym_3763 (H u0) B * aux_sym_1133 ℝ (fun u => aux_sym_1133 ℝ K u (I * w)) u0 w).trace := fun w => by
    rw [(hφ w).fderiv_eq, trace_deriv_of_matrix_lem aux_sym_8118 aux_sym_3777 B hH hK h_step_39270 h_step_45284 hB w]
  have h_step_14397 : aux_sym_1133 ℝ (fun u => aux_sym_1133 ℝ K u (I * I)) u0 I = -aux_sym_1133 ℝ (fun u => aux_sym_1133 ℝ K u (I * 1)) u0 1 := by
    have h2 := ((aux_sym_8118 ℝ ℂ {u0}).2.1 p p K hK I).2 u0 (Set.mem_singleton u0) 1
    simp only [Complex.I_mul_I, mul_one, eq_of_matrix_complex_lem_258]
    rw [eq_of_matrix_complex_lem_120, h2]
  have hsym : ∀ w, (H u0 * aux_sym_1133 ℝ K u0 (I * w)).IsSymm := fun w => by
    rw [← h_step_45284 w]
    exact of_matrix_complex_lem_99 (aux_sym_398.mono fun u hu => hu.1) w
  obtain ⟨h_step_33655, -⟩ := h_step_14965 p r (H u0) _ B h_step_39270 (hsym 1) hB
  obtain ⟨h_step_1054, aux_sym_5944⟩ := h_step_14965 p r (H u0) _ B h_step_39270 (hsym I) hB
  have h_step_51591 : aux_sym_2369 (fun u => matrixDetLogDef_2 (H u) B) u0 =
      (aux_sym_3763 (H u0) B * aux_sym_1133 ℝ K u0 (I * 1) * (1 - aux_sym_3763 (H u0) B) * aux_sym_1133 ℝ K u0 (I * 1)).trace +
      (aux_sym_3763 (H u0) B * aux_sym_1133 ℝ K u0 (I * I) * (1 - aux_sym_3763 (H u0) B) * aux_sym_1133 ℝ K u0 (I * I)).trace := by
    simp only [aux_sym_2369]
    rw [h_step_6366 1, h_step_6366 I, h_step_14397, Matrix.mul_neg, Matrix.trace_neg]
    ring
  refine ⟨h_step_51591 ▸ add_nonneg h_step_33655 h_step_1054, fun h0 => ?_⟩
  rw [h_step_51591] at h0
  obtain ⟨C, hC⟩ := aux_sym_5944 (by linarith)
  refine ⟨-C, ?_⟩
  rw [Complex.I_mul_I, eq_of_matrix_complex_lem_258, Matrix.neg_mul] at hC
  rw [Matrix.mul_neg, ← hC, neg_neg]

end aux_sym_9078.aux_sym_5475
