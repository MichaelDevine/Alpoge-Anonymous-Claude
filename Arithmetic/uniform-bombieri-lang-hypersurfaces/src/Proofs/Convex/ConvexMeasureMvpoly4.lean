import Proofs.General.AuxLemmas649
import Proofs.Matrix.MatrixDetComplex4
import Proofs.Measure.MeasureMatrixDetEq7
import Proofs.Matrix.MatrixDetTraceEq4
import Proofs.Convex.ConvexMeasureMvpoly2
import Proofs.Measure.MeasureMvpolyMatrixEq3
import Proofs.Measure.MeasureMatrixComplexLe5
import Proofs.Matrix.MatrixTraceSubmoduleEq12

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376

open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MatrixDetNs36
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MeasureMatrixNs5
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MatrixDetNs11
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.ConvexMeasureNs
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MeasureMvpolyNs23
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MeasureMatrixNs53
open aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3344.AuxNs2236.MatrixTraceNs7

private def aux_decl_231 {P : ℕ} (u : AuxStruct22 P) : AuxStruct22 P := ((Real.sqrt (aux_sym_1914 u))⁻¹ : ℂ) • u

private theorem aux_eq_lem_2454 {P : ℕ} (a : ℂ) (u : AuxStruct22 P) : aux_sym_1914 (a • u) = ‖a‖ ^ 2 * aux_sym_1914 u := by
  unfold aux_sym_1914
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem aux_lt_lem_989 {P : ℕ} {u : AuxStruct22 P} (hu : u ≠ 0) : 0 < aux_sym_1914 u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  unfold aux_sym_1914
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem aux_eq_lem_7363 {P : ℕ} {u : AuxStruct22 P} (hu : u ≠ 0) : aux_sym_1914 (aux_decl_231 u) = 1 := by
  have hp := aux_lt_lem_989 hu
  unfold aux_decl_231
  rw [aux_eq_lem_2454, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem complex_sqrt_eq_lem_4 {P : ℕ} {u : AuxStruct22 P} (hu : u ≠ 0) :
    u = (Real.sqrt (aux_sym_1914 u) : ℂ) • aux_decl_231 u := by
  have hs : (Real.sqrt (aux_sym_1914 u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (aux_lt_lem_989 hu)).ne'
  unfold aux_decl_231
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem eq_of_complex_norm_lem_15 {P : ℕ} (u : AuxStruct22 P) {a : ℂ} (ha : ‖a‖ = 1) :
    aux_decl_231 (a • u) = a • aux_decl_231 u := by
  unfold aux_decl_231
  rw [aux_eq_lem_2454, ha, one_pow, one_mul, smul_comm]

private theorem continuous_lem_78 {P : ℕ} {u : AuxStruct22 P} (hu : u ≠ 0) : ContinuousAt aux_decl_231 u := by
  have hc : Continuous (aux_sym_1914 (ι := Fin P)) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2
  have hs : (Real.sqrt (aux_sym_1914 u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (aux_lt_lem_989 hu)).ne'
  show ContinuousAt (fun v : AuxStruct22 P => ((Real.sqrt (aux_sym_1914 v))⁻¹ : ℂ) • v) u
  exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hc)).continuousAt.inv₀ hs).smul
    continuousAt_id

private theorem norm_eq_of_complex_lem_9 {N n : ℕ} (hG : sum_aux_7) (a : ℂ) (u : AuxStruct22 N) (V : Fin n → AuxStruct22 N) :
    aux_decl_156 (Fin.cons (a • u) V : Fin (n + 1) → AuxStruct22 N) = ‖a‖ ^ 2 * aux_decl_156 (Fin.cons u V : Fin (n + 1) → AuxStruct22 N) := by
  have h := ((hG N (n + 1)).1 (Fin.cons u V : Fin (n + 1) → AuxStruct22 N)).2.2
    (Matrix.diagonal (Fin.cons a fun _ => 1))
  have hB : (fun i => ∑ j, Matrix.diagonal (Fin.cons a fun _ => (1 : ℂ)) i j •
      (Fin.cons u V : Fin (n + 1) → AuxStruct22 N) j) = (Fin.cons (a • u) V : Fin (n + 1) → AuxStruct22 N) := by
    funext i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj.symm, zero_smul]) (by simp),
      Matrix.diagonal_apply_eq]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hB, Matrix.det_diagonal, Fin.prod_univ_succ] at h
  simpa using h


private theorem mvpoly_eval_eq_lem_42 {N R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N)
    (c : AuxStruct22 R) : aux_decl_119 σ y c = ∑ i, c i • fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [aux_decl_119, Finset.sum_apply]

private def mvpolyEvalDef_32 {N n : ℕ} (C : Pair N n) (y : AuxStruct22 N) (i : Fin C.R) : AuxStruct22 N :=
  fun l => MvPolynomial.eval y (C.field i l)

private def mvpolyEvalDef_48 {N n : ℕ} (C : Pair N n) (y : AuxStruct22 N) (i : Fin C.R) : AuxStruct22 C.P :=
  fun a => MvPolynomial.eval y (C.value i a)

private def mvpolyEvalDef_27 {N n : ℕ} (C : Pair N n) (y : AuxStruct22 N) : AuxStruct22 C.P :=
  fun a => MvPolynomial.eval y (C.euler a)

private def matrixTraceComplexDef_2 {N n : ℕ} (C : Pair N n) (H : AuxStruct22 N → Fin N → Fin N → ℂ) (φ : AuxStruct22 N → ℝ)
    (y : AuxStruct22 N) (h : Matrix (Fin C.R) (Fin C.R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : AuxStruct22 C.R, m * aux_sym_1914 x ≤ (star x ⬝ᵥ h *ᵥ x).re) ∧
  (Matrix.of (H y) * matrixComplexSumDef_7 (mvpolyEvalDef_32 C y) h).trace.re < n ∧
  Real.exp (-φ y) / aux_sym_1914 (mvpolyEvalDef_27 C y) < matrixDetComplexDef_35 n
    (matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C y)) * matrixComplexSumDef_7 (mvpolyEvalDef_48 C y) h * matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C y)))

private theorem eq_of_matrix_complex_lem_226 {N R : ℕ} (s : Fin R → AuxStruct22 N) (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) :
    matrixComplexSumDef_7 s (c₁ + c₂) = matrixComplexSumDef_7 s c₁ + matrixComplexSumDef_7 s c₂ := by
  simp only [matrixComplexSumDef_7, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem eq_of_matrix_complex_lem_222 {N R : ℕ} (s : Fin R → AuxStruct22 N) (t : ℝ) (c : Matrix (Fin R) (Fin R) ℂ) :
    matrixComplexSumDef_7 s (t • c) = t • matrixComplexSumDef_7 s c := by
  simp only [matrixComplexSumDef_7, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem eq_of_matrix_complex_lem_231 {k R : ℕ} (S : Matrix (Fin k) (Fin R) ℂ) (w : AuxStruct22 R) :
    aux_sym_1413 (Sᴴ * S) w = aux_sym_1914 (S *ᵥ w) := by
  unfold aux_sym_1413 aux_sym_1914
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem of_matrix_complex_lem_40 {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (t : ℝ) :
    (t • c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc.eq, star_trivial]

private theorem eq_of_matrix_complex_lem_205 {R : ℕ} (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) (x : AuxStruct22 R) :
    (star x ⬝ᵥ (a • c₁ + b • c₂) *ᵥ x).re = a * (star x ⬝ᵥ c₁ *ᵥ x).re + b * (star x ⬝ᵥ c₂ *ᵥ x).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private theorem trace_eq_of_matrix_complex_lem_2 {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : Fin R → AuxStruct22 N)
    (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) :
    (A * matrixComplexSumDef_7 s (a • c₁ + b • c₂)).trace.re = a * (A * matrixComplexSumDef_7 s c₁).trace.re + b * (A * matrixComplexSumDef_7 s c₂).trace.re := by
  rw [eq_of_matrix_complex_lem_226, eq_of_matrix_complex_lem_222, eq_of_matrix_complex_lem_222, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]

private theorem continuous_lem_26 {P : ℕ} : Continuous (aux_sym_1914 (ι := Fin P)) :=
  continuous_finsetSum _ fun i _ => (continuous_norm.comp (continuous_apply i)).pow 2


theorem aux_lem_17927 : AuxNs2236 := by
  intro h_step_28269 h_step_41740 h_step_14264 aux_sym_9179 N n C δ φ hsup
  obtain ⟨h_step_20265, -, -⟩ := h_step_41740 N n C.toPair.toCone
  obtain ⟨⟨H, h_step_3871, hH⟩, ⟨aux_sym_3389, aux_sym_989⟩, -, -⟩ := aux_sym_9179 N n C δ φ hsup.1
  set S : Set (AuxStruct22 N) := {y ∈ C.aux_sym_8060 | aux_sym_1914 y = 1} with h_step_38171
  have hcf : ∀ y c, aux_decl_119 C.field y c = ∑ i, c i • mvpolyEvalDef_32 C.toPair y i := fun y c => mvpoly_eval_eq_lem_42 _ _ _
  have h_step_8070 : ∀ y c, aux_decl_119 C.value y c = ∑ i, c i • mvpolyEvalDef_48 C.toPair y i := fun y c => mvpoly_eval_eq_lem_42 _ _ _
  have h_step_27226 : ∀ y (c : Fin n → AuxStruct22 C.R), C.aux_sym_77 y c =
      Fin.cons (mvpolyEvalDef_27 C.toPair y) fun j => ∑ i, c j i • mvpolyEvalDef_48 C.toPair y i := by
    intro y c
    simp only [Pair.aux_sym_77, h_step_8070]
    rfl
  have h_step_26561 : ∀ y ∈ C.aux_sym_8060, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine eq_zero_of_matrix_complex_lem_17 ((hH y hy).1) fun V a => ?_
    have := ((aux_sym_989 y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hu0 : ∀ y ∈ S, mvpolyEvalDef_27 C.toPair y ≠ 0 := by
    rintro y ⟨hy, hy1⟩ hu
    obtain ⟨-, -, aux_sym_5181, ⟨c, h_step_52055, hcu⟩, -⟩ := C.fibre y hy
    have h0 : aux_decl_119 C.field y c = 0 := aux_sym_5181 c (hcu.trans hu)
    rw [h_step_52055] at h0
    subst h0
    simp [aux_sym_1914] at hy1
  have h_step_13830 : ∀ y ∈ S, 0 < aux_sym_1914 (mvpolyEvalDef_27 C.toPair y) := fun y hy => aux_lt_lem_989 (hu0 y hy)
  have hv1 : ∀ y ∈ S, aux_sym_1914 (aux_decl_231 (mvpolyEvalDef_27 C.toPair y)) = 1 := fun y hy => aux_eq_lem_7363 (hu0 y hy)
  have h_step_2303 : ∀ y ∈ S, ∀ ξ : AuxStruct22 C.P, ξ ⬝ᵥ aux_decl_231 (mvpolyEvalDef_27 C.toPair y) = 0 → ξ ⬝ᵥ mvpolyEvalDef_27 C.toPair y = 0 := by
    intro y hy ξ hξ
    rw [complex_sqrt_eq_lem_4 (hu0 y hy), dotProduct_smul, hξ, smul_zero]
  have h_step_8739 : ∀ y ∈ S, ∀ V : Fin n → AuxStruct22 C.P, aux_decl_156 (Fin.cons (mvpolyEvalDef_27 C.toPair y) V : Fin (n + 1) → AuxStruct22 C.P) =
      aux_sym_1914 (mvpolyEvalDef_27 C.toPair y) * aux_decl_156 (Fin.cons (aux_decl_231 (mvpolyEvalDef_27 C.toPair y)) V : Fin (n + 1) → AuxStruct22 C.P) := by
    intro y hy V
    have h := norm_eq_of_complex_lem_9 h_step_28269 (Real.sqrt (aux_sym_1914 (mvpolyEvalDef_27 C.toPair y)) : ℂ) (aux_decl_231 (mvpolyEvalDef_27 C.toPair y)) V
    rw [← complex_sqrt_eq_lem_4 (hu0 y hy), Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (h_step_13830 y hy).le] at h
    exact h
  have aux_sym_5181 : ∀ y ∈ C.aux_sym_8060, ∀ d : AuxStruct22 C.R, ∑ i, d i • mvpolyEvalDef_48 C.toPair y i = 0 →
      ∑ i, d i • mvpolyEvalDef_32 C.toPair y i = 0 := by
    intro y hy d hd
    have := (C.fibre y hy).2.2.1 d
    rw [hcf, h_step_8070] at this
    exact this hd
  have h_step_9816 : ∀ y ∈ S, ∃ d : AuxStruct22 C.R, ∑ i, d i • mvpolyEvalDef_48 C.toPair y i = aux_decl_231 (mvpolyEvalDef_27 C.toPair y) ∧
      Matrix.of (H y) *ᵥ ∑ i, d i • mvpolyEvalDef_32 C.toPair y i = 0 := by
    intro y hy
    obtain ⟨d, aux_sym_7270, h_step_37899⟩ := (C.fibre y hy.1).2.2.2.1
    rw [hcf] at aux_sym_7270
    rw [h_step_8070] at h_step_37899
    refine ⟨((Real.sqrt (aux_sym_1914 (mvpolyEvalDef_27 C.toPair y)))⁻¹ : ℂ) • d, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [h_step_37899]
      rfl
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [aux_sym_7270, Matrix.mulVec_smul, h_step_26561 y hy.1, smul_zero]
  have aux_sym_4336 : ∀ y ∈ C.aux_sym_8060, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → AuxStruct22 C.R), y ∈ S → h.IsHermitian →
      (∀ ξ : AuxStruct22 C.P, ξ ⬝ᵥ aux_decl_231 (mvpolyEvalDef_27 C.toPair y) = 0 →
        aux_sym_1914 (fun j => ξ ⬝ᵥ ∑ i, c j i • mvpolyEvalDef_48 C.toPair y i) = aux_sym_1413 h fun i => ξ ⬝ᵥ mvpolyEvalDef_48 C.toPair y i) →
      ∑ j, C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c j)) = (Matrix.of (H y) * matrixComplexSumDef_7 (mvpolyEvalDef_32 C.toPair y) h).trace.re := by
    intro y hy h c hyS hh hξ
    simp only [(hH y hy).2, hcf]
    exact trace_sum_eq_of_matrix_lem_7 (hv1 y hyS) (hH y hy).1 hh (aux_sym_5181 y hy) (h_step_9816 y hyS) hξ
  have hΓ : ∀ y ∈ S, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → AuxStruct22 C.R), h.IsHermitian →
      (∀ ξ : AuxStruct22 C.P, ξ ⬝ᵥ aux_decl_231 (mvpolyEvalDef_27 C.toPair y) = 0 →
        aux_sym_1914 (fun j => ξ ⬝ᵥ ∑ i, c j i • mvpolyEvalDef_48 C.toPair y i) = aux_sym_1413 h fun i => ξ ⬝ᵥ mvpolyEvalDef_48 C.toPair y i) →
      aux_decl_156 (C.aux_sym_77 y c) = aux_sym_1914 (mvpolyEvalDef_27 C.toPair y) * matrixDetComplexDef_35 n (matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair y)) *
        matrixComplexSumDef_7 (mvpolyEvalDef_48 C.toPair y) h * matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair y))) := by
    intro y hy h c hh hξ
    rw [h_step_27226, h_step_8739 y hy, eq_of_matrix_complex_lem_25 h_step_28269 (hv1 y hy) hh hξ]
  have hconv : ∀ y ∈ S, Convex ℝ {h | h.IsHermitian ∧ matrixTraceComplexDef_2 C.toPair H φ y h} := by
    rintro y hyS c₁ ⟨hh₁, ⟨m₁, hm₁, h_step_49358⟩, hΦ₁, h_step_29188⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, h_step_20366⟩, hΦ₂, h_step_55465⟩ a b ha hb hab
    have hy := hyS.1
    obtain ⟨c, hc⟩ := (h_step_14264 N n C.toPair y hy).1
    have h_step_7101 : ∀ i, mvpolyEvalDef_48 C.toPair y i ∈ Submodule.span ℂ (Set.range
        (Fin.cons (aux_decl_231 (mvpolyEvalDef_27 C.toPair y)) fun j => ∑ k, c j k • mvpolyEvalDef_48 C.toPair y k :
          Fin (n + 1) → AuxStruct22 C.P)) := by
      intro i
      obtain ⟨a₀, a', hwa, -⟩ := ((h_step_14264 N n C.toPair y hy).2.1 c hc).1 (Pi.single i 1)
      have hwi : aux_decl_119 C.value y (Pi.single i 1) = mvpolyEvalDef_48 C.toPair y i := by
        rw [h_step_8070]
        simp [Pi.single_apply]
      have h_step_28086 : mvpolyEvalDef_27 C.toPair y ∈ Submodule.span ℂ (Set.range
          (Fin.cons (aux_decl_231 (mvpolyEvalDef_27 C.toPair y)) fun j => ∑ k, c j k • mvpolyEvalDef_48 C.toPair y k :
            Fin (n + 1) → AuxStruct22 C.P)) := by
        have h0 : aux_decl_231 (mvpolyEvalDef_27 C.toPair y) ∈ Submodule.span ℂ (Set.range
            (Fin.cons (aux_decl_231 (mvpolyEvalDef_27 C.toPair y)) fun j => ∑ k, c j k • mvpolyEvalDef_48 C.toPair y k :
              Fin (n + 1) → AuxStruct22 C.P)) := Submodule.subset_span ⟨0, by simp⟩
        have h1 := Submodule.smul_mem _ (Real.sqrt (aux_sym_1914 (mvpolyEvalDef_27 C.toPair y)) : ℂ) h0
        rwa [← complex_sqrt_eq_lem_4 (hu0 y hyS)] at h1
      rw [← hwi, hwa, h_step_27226, Fin.cons_zero]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ h_step_28086)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
      simp [h_step_8070]
    obtain ⟨U, M, aux_sym_8203⟩ := matrix_complex_eq_of_submodule_lem_2 (hv1 y hyS) h_step_7101
    have hpos : 0 < Real.exp (-φ y) / aux_sym_1914 (mvpolyEvalDef_27 C.toPair y) := div_pos (Real.exp_pos _) (h_step_13830 y hyS)
    refine ⟨(of_matrix_complex_lem_40 hh₁ a).add (of_matrix_complex_lem_40 hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [eq_of_matrix_complex_lem_205]
      nlinarith [mul_le_mul_of_nonneg_left (h_step_49358 x) ha, mul_le_mul_of_nonneg_left (h_step_20366 x) hb]
    · show (Matrix.of (H y) * matrixComplexSumDef_7 (mvpolyEvalDef_32 C.toPair y) (a • c₁ + b • c₂)).trace.re < n
      rw [trace_eq_of_matrix_complex_lem_2]
      have h1 : a * (Matrix.of (H y) * matrixComplexSumDef_7 (mvpolyEvalDef_32 C.toPair y) c₁).trace.re ≤ a * n :=
        mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * matrixComplexSumDef_7 (mvpolyEvalDef_32 C.toPair y) c₂).trace.re ≤ b * n :=
        mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : AuxStruct22 C.R,
          m * aux_sym_1914 x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, h_step_33369⟩
        exact (of_matrix_complex_lem_93 hc hm h_step_33369).posSemidef.transpose.conjTranspose_mul_mul_same M
      have h_step_5595 : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          matrixDetComplexDef_35 n (matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair y)) * matrixComplexSumDef_7 (mvpolyEvalDef_48 C.toPair y) c *
            matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair y))) = (Mᴴ * cᵀ * M).det.re * aux_decl_156 (N := C.P) (fun a l => U l a) :=
        fun c hc => by rw [aux_sym_8203 c, det_eq_of_matrix_complex_lem_6 h_step_28269 U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, h_step_49358⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, h_step_20366⟩
      have h_step_22972 := h_step_5595 c₁ hP₁ ▸ h_step_29188
      have h_step_23537 := h_step_5595 c₂ hP₂ ▸ h_step_55465
      have h_step_45134 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < aux_decl_156 (N := C.P) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos h_step_45134 hg
        linarith
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := det_sum_lt_of_matrix_lem (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos hpos hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 h_step_22972
          · simpa using (div_lt_iff₀ hg).2 h_step_23537)
      have h_step_50056 : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) / aux_sym_1914 (mvpolyEvalDef_27 C.toPair y) < matrixDetComplexDef_35 n
        (matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair y)) * matrixComplexSumDef_7 (mvpolyEvalDef_48 C.toPair y) (a • c₁ + b • c₂) *
          matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair y)))
      rw [h_step_5595 _ h_step_50056, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ h, matrixTraceComplexDef_2 C.toPair H φ y h →
      ∀ᶠ p in 𝓝 (y, h), p.1 ∈ S → matrixTraceComplexDef_2 C.toPair H φ p.1 p.2 := by
    rintro y hyS h ⟨⟨m, hm, h_step_33369⟩, hΦ, hΓ⟩
    have hy := hyS.1
    have aux_sym_9897 : Continuous fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ => mvpolyEvalDef_32 C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.field i l)).comp continuous_fst
    have hwc : Continuous fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ => mvpolyEvalDef_48 C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.value i l)).comp continuous_fst
    have huc : Continuous fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ => mvpolyEvalDef_27 C.toPair p.1 :=
      continuous_pi fun l => (MvPolynomial.continuous_eval (C.euler l)).comp continuous_fst
    have hF : Continuous fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ => matrixComplexSumDef_7 (mvpolyEvalDef_32 C.toPair p.1) p.2 :=
      (matrix_complex_lem_38 (N := N) (R := C.R)).comp (aux_sym_9897.prodMk continuous_snd)
    have h_step_9403 : Continuous fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ => matrixComplexSumDef_7 (mvpolyEvalDef_48 C.toPair p.1) p.2 :=
      Continuous.comp (g := fun q : (Fin C.R → AuxStruct22 C.P) × Matrix (Fin C.R) (Fin C.R) ℂ => matrixComplexSumDef_7 q.1 q.2)
        (f := fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ => (mvpolyEvalDef_48 C.toPair p.1, p.2))
        matrix_complex_lem_38 (hwc.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}, p.1 ∈ C.aux_sym_8060 := fun p hp => hp.1
    have h_step_9457 : ContinuousWithinAt (fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, h) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, h)) (h_step_3871 y hy) continuous_fst.continuousWithinAt hT
    have h_step_46657 : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have h_step_43393 : ContinuousWithinAt (fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (Matrix.of (H p.1) * matrixComplexSumDef_7 (mvpolyEvalDef_32 C.toPair p.1) p.2).trace.re) {p | p.1 ∈ S} (y, h) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, h))
        (f := fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), matrixComplexSumDef_7 (mvpolyEvalDef_32 C.toPair p.1) p.2))
        h_step_46657.continuousAt (h_step_9457.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        Real.exp (-φ p.1) / aux_sym_1914 (mvpolyEvalDef_27 C.toPair p.1)) {p | p.1 ∈ S} (y, h) := by
      have : ContinuousWithinAt φ C.aux_sym_8060 y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact ((this.comp continuous_fst.continuousWithinAt hT).neg.rexp).div
        (continuous_lem_26.comp huc).continuousWithinAt (h_step_13830 y hyS).ne'
    have hN : ContinuousAt (fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ => aux_decl_231 (mvpolyEvalDef_27 C.toPair p.1))
        (y, h) :=
      ContinuousAt.comp (g := aux_decl_231) (f := fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ => mvpolyEvalDef_27 C.toPair p.1)
        (x := (y, h)) (continuous_lem_78 (hu0 y hyS)) huc.continuousAt
    have hq : Continuous fun q : AuxStruct22 C.P × Matrix (Fin C.P) (Fin C.P) ℂ =>
        matrixDetComplexDef_35 n (matrixComplexDef_23 q.1 * q.2 * matrixComplexDef_23 q.1) :=
      continuous_lem_123.comp (((continuous_lem_139.comp continuous_fst).matrix_mul continuous_snd).matrix_mul
        (continuous_lem_139.comp continuous_fst))
    have h_step_5971 : ContinuousAt (fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ => matrixDetComplexDef_35 n
        (matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair p.1)) * matrixComplexSumDef_7 (mvpolyEvalDef_48 C.toPair p.1) p.2 *
          matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair p.1)))) (y, h) :=
      hq.continuousAt.comp (f := fun p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (aux_decl_231 (mvpolyEvalDef_27 C.toPair p.1), matrixComplexSumDef_7 (mvpolyEvalDef_48 C.toPair p.1) p.2)) (hN.prodMk h_step_9403.continuousAt)
    have h1 : ∀ᶠ p in 𝓝[{p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        (Matrix.of (H p.1) * matrixComplexSumDef_7 (mvpolyEvalDef_32 C.toPair p.1) p.2).trace.re < n :=
      h_step_43393.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : AuxStruct22 N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        Real.exp (-φ p.1) / aux_sym_1914 (mvpolyEvalDef_27 C.toPair p.1) < matrixDetComplexDef_35 n
          (matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair p.1)) * matrixComplexSumDef_7 (mvpolyEvalDef_48 C.toPair p.1) p.2 *
            matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair p.1))) :=
      hφw.eventually_lt h_step_5971.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, h)).eventually (eventually_nhds_le_of_matrix_lem hm h_step_33369)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have aux_sym_8036 : ∀ y ∈ S, ∃ h, h.IsHermitian ∧ matrixTraceComplexDef_2 C.toPair H φ y h := by
    intro y hyS
    have hy := hyS.1
    have hy1 := hyS.2
    obtain ⟨c, hc, h_step_55820, h_step_35318⟩ := hsup.2 y hy
    set S' : Matrix (Fin n) (Fin C.R) ℂ := Matrix.of c with hS'
    have hξ : ∀ ξ : AuxStruct22 C.P, aux_sym_1914 (fun j => ξ ⬝ᵥ ∑ i, c j i • mvpolyEvalDef_48 C.toPair y i) =
        aux_sym_1413 (S'ᴴ * S') fun i => ξ ⬝ᵥ mvpolyEvalDef_48 C.toPair y i := by
      intro ξ
      rw [eq_of_matrix_complex_lem_231]
      congr 1
      funext j
      rw [dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    have h_step_42939 : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    rw [aux_sym_4336 y hy (S'ᴴ * S') c hyS h_step_42939 fun ξ _ => hξ ξ] at h_step_55820
    rw [hy1, one_pow, mul_one, hΓ y hyS (S'ᴴ * S') c h_step_42939 fun ξ _ => hξ ξ] at h_step_35318
    have h_step_24668 : Real.exp (-φ y) / aux_sym_1914 (mvpolyEvalDef_27 C.toPair y) < matrixDetComplexDef_35 n
        (matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair y)) * matrixComplexSumDef_7 (mvpolyEvalDef_48 C.toPair y) (S'ᴴ * S') *
          matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair y))) := by
      rw [div_lt_iff₀ (h_step_13830 y hyS)]
      linarith
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin C.R) (Fin C.R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h_step_43193 : ∀ᶠ t in 𝓝 (0 : ℝ),
        (Matrix.of (H y) * matrixComplexSumDef_7 (mvpolyEvalDef_32 C.toPair y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * matrixComplexSumDef_7 (mvpolyEvalDef_32 C.toPair y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (matrix_complex_lem_38.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using h_step_55820)
    have h_step_38124 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) / aux_sym_1914 (mvpolyEvalDef_27 C.toPair y) < matrixDetComplexDef_35 n
        (matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair y)) * matrixComplexSumDef_7 (mvpolyEvalDef_48 C.toPair y) (S'ᴴ * S' + t • 1) *
          matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair y))) := by
      have : Continuous fun t : ℝ => matrixDetComplexDef_35 n (matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair y)) *
          matrixComplexSumDef_7 (mvpolyEvalDef_48 C.toPair y) (S'ᴴ * S' + t • 1) * matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair y))) :=
        continuous_lem_123.comp ((continuous_const.matrix_mul
          (matrix_complex_lem_38.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using h_step_24668)
    have aux_sym_398 : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (h_step_43193.and h_step_38124)
    obtain ⟨t, ⟨h_step_46081, h_step_42561⟩, ht⟩ := (aux_sym_398.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, h_step_42939.add (of_matrix_complex_lem_40 Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩,
      h_step_46081, h_step_42561⟩
    have := eq_of_matrix_complex_lem_231 S' x
    unfold aux_sym_1413 at this
    have hx : 0 ≤ aux_sym_1914 (S' *ᵥ x) := Finset.sum_nonneg fun _ _ => by positivity
    have hxx : (star x ⬝ᵥ x).re = aux_sym_1914 x := by
      simp only [aux_sym_1914, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, hxx]
    linarith
  have h_step_7752 : ∀ y ∈ S, ∀ h, matrixTraceComplexDef_2 C.toPair H φ y h → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      matrixTraceComplexDef_2 C.toPair H φ (a • y) h := by
    rintro y ⟨hy, hy1⟩ h ⟨h_step_33369, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨aux_sym_7270, h_step_37899, hde⟩ := C.degrees
    have hsa : mvpolyEvalDef_32 C.toPair (a • y) = fun i => a ^ C.e • mvpolyEvalDef_32 C.toPair y i := by
      funext i l
      simp [mvpolyEvalDef_32, eval_eq_lem_43 (aux_sym_7270 i l) a y, smul_eq_mul]
    have hwa : mvpolyEvalDef_48 C.toPair (a • y) = fun i => a ^ (C.e + C.k) • mvpolyEvalDef_48 C.toPair y i := by
      funext i l
      simp [mvpolyEvalDef_48, eval_eq_lem_43 (h_step_37899 i l) a y, smul_eq_mul]
    have hua : mvpolyEvalDef_27 C.toPair (a • y) = a ^ (C.k + 1) • mvpolyEvalDef_27 C.toPair y := by
      funext l
      simp [mvpolyEvalDef_27, eval_eq_lem_43 (hde l) a y, smul_eq_mul]
    have hae : ∀ m : ℕ, ‖a ^ m‖ = 1 := fun m => by rw [norm_pow, ha, one_pow]
    have h_step_35348 : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine eq_of_matrix_complex_lem_293 (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((aux_sym_989 y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, norm_eq_of_matrix_complex_lem_2, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨h_step_33369, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * matrixComplexSumDef_7 (mvpolyEvalDef_32 C.toPair (a • y)) h).trace.re < n
      rw [h_step_35348, hsa, eq_of_matrix_complex_lem_68 _ _ (hae _)]
      exact hΦ
    · show Real.exp (-φ (a • y)) / aux_sym_1914 (mvpolyEvalDef_27 C.toPair (a • y)) < matrixDetComplexDef_35 n
        (matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair (a • y))) * matrixComplexSumDef_7 (mvpolyEvalDef_48 C.toPair (a • y)) h *
          matrixComplexDef_23 (aux_decl_231 (mvpolyEvalDef_27 C.toPair (a • y))))
      rw [hφa, hua, eq_of_complex_norm_lem_15 _ (hae _), eq_of_complex_norm_lem_23 _ (hae _), aux_eq_lem_2454, hae, one_pow, one_mul, hwa,
        eq_of_matrix_complex_lem_68 _ _ (hae _)]
      exact hΓ
  obtain ⟨hc, h_step_13127⟩ := mvpoly_matrix_mem_of_convex_lem h_step_20265 (fun y hy => hy.2) _ hconv hopen aux_sym_8036 h_step_7752
  refine ⟨hc, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨h_step_42939, ⟨m, hm, h_step_33369⟩, hΦ, h_step_25433⟩ := h_step_13127 y hyS
  refine ⟨of_matrix_complex_lem_93 h_step_42939 hm h_step_33369, fun c _ hξ => ⟨?_, ?_⟩⟩
  · have h_step_26704 : ∀ ξ : AuxStruct22 C.P, ξ ⬝ᵥ aux_decl_231 (mvpolyEvalDef_27 C.toPair y) = 0 →
        aux_sym_1914 (fun j => ξ ⬝ᵥ ∑ i, c j i • mvpolyEvalDef_48 C.toPair y i) =
          aux_sym_1413 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ mvpolyEvalDef_48 C.toPair y i := fun ξ h_step_12211 => by
      have := hξ ξ (h_step_2303 y hyS ξ h_step_12211)
      simp only [h_step_8070] at this
      exact this
    rw [aux_sym_4336 y hy _ c hyS h_step_42939 h_step_26704]
    exact hΦ.le
  · have h_step_26704 : ∀ ξ : AuxStruct22 C.P, ξ ⬝ᵥ aux_decl_231 (mvpolyEvalDef_27 C.toPair y) = 0 →
        aux_sym_1914 (fun j => ξ ⬝ᵥ ∑ i, c j i • mvpolyEvalDef_48 C.toPair y i) =
          aux_sym_1413 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ mvpolyEvalDef_48 C.toPair y i := fun ξ h_step_12211 => by
      have := hξ ξ (h_step_2303 y hyS ξ h_step_12211)
      simp only [h_step_8070] at this
      exact this
    rw [hΓ y hyS _ c h_step_42939 h_step_26704]
    rw [div_lt_iff₀ (h_step_13830 y hyS)] at h_step_25433
    linarith

end aux_sym_5167.AuxNs5459.AuxNs376
