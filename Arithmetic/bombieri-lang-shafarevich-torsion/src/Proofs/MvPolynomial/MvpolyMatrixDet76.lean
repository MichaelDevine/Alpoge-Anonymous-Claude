import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet115
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

section Calculus
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

private lemma aux_sym_3368 {σ : Type} (f : E → σ → ℝ) (x : E)
    (hf : ∀ e, AnalyticAt ℝ (fun y => f y e) x) (P : MvPolynomial σ ℝ) :
    AnalyticAt ℝ (fun y => MvPolynomial.eval (f y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hf i)

private lemma mvpoly_analytic_lem {σ : Type} (f : E → σ → ℝ) (x : E)
    (hf : ∀ e, AnalyticAt ℝ (fun y => f y e) x) (P : MvPolynomial σ ℝ)
    (hP : 0 < MvPolynomial.eval (f x) P) :
    AnalyticAt ℝ (fun y => Real.log (MvPolynomial.eval (f y) P)) x :=
  AnalyticAt.comp (f := fun y => MvPolynomial.eval (f y) P) (analyticAt_log hP)
    (aux_sym_3368 f x hf P)

private lemma eval_le_lem_15 {σ : Type} (P : MvPolynomial σ ℝ) : ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧
    ∀ (x : σ → ℝ) (X : ℝ), 1 ≤ X → (∀ e, |x e| ≤ X) → |MvPolynomial.eval x P| ≤ A * X ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, 0, abs_nonneg a, fun x X _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨A, d, hA, h⟩ := hp
    obtain ⟨A', d', hA', h'⟩ := hq
    refine ⟨A + A', max d d', add_nonneg hA hA', fun x X hX hx => ?_⟩
    rw [MvPolynomial.eval_add, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((h x X hX hx).trans ?_) ((h' x X hX hx).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_left d d')) hA
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_right d d')) hA'
  | mul_X p i hp =>
    obtain ⟨A, d, hA, h⟩ := hp
    refine ⟨A, d + 1, hA, fun x X hX hx => ?_⟩
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (h x X hX hx) (hx i) (abs_nonneg _)
      (mul_nonneg hA (pow_nonneg (zero_le_one.trans hX) d))

variable {m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma sum_eq_of_matrix_linear_map_lem (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (M : Matrix m n ℝ) (i : m')
    (j : n') : L M i j = ∑ k, ∑ l, M k l * L (single k l 1) i j := by
  conv_lhs => rw [matrix_eq_sum_single M]
  have hs : ∀ k l, single k l (M k l) = M k l • single k l (1 : ℝ) := fun k l => by
    ext a b
    by_cases h : k = a ∧ l = b <;> simp_all
  simp only [hs, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private lemma of_matrix_linear_map_lem (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (s : Set E)
    (hF : matrixDef_329 ℝ F s) : matrixDef_329 ℝ (fun x => L (F x)) s := by
  intro i j x hx
  have he : (fun y => L (F y) i j) = ∑ k, ∑ l, fun y => F y k l * L (single k l 1) i j := by
    ext y
    simp [sum_eq_of_matrix_linear_map_lem L (F y) i j, Finset.sum_apply]
  rw [he]
  exact Finset.analyticAt_sum _ fun k _ => Finset.analyticAt_sum _ fun l _ =>
    (hF k l x hx).mul analyticAt_const

private lemma eq_of_matrix_linear_map_lem_8 (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x) :
    aux_sym_1133 ℝ (fun y => L (F y)) x v = L (aux_sym_1133 ℝ F x v) := by
  ext i j
  have he : (fun y => L (F y) i j) = fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j :=
    funext fun y => sum_eq_of_matrix_linear_map_lem L (F y) i j
  have hd : HasFDerivAt (fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j)
      (∑ k, ∑ l, L (single k l 1) i j • fderiv ℝ (fun y => F y k l) x) x :=
    HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => (hF k l).hasFDerivAt.mul_const _
  rw [sum_eq_of_matrix_linear_map_lem L (aux_sym_1133 ℝ F x v) i j]
  simp only [aux_sym_1133, of_apply, he, hd.fderiv, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, mul_comm]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma deriv_eq_lem_19 (F : E' → Matrix m n ℝ) (τ : E → E') (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) (τ x)) (hτ : DifferentiableAt ℝ τ x) :
    aux_sym_1133 ℝ (fun y => F (τ y)) x v = aux_sym_1133 ℝ F (τ x) (fderiv ℝ τ x v) := by
  ext i j
  have h := fderiv_comp x (hF i j) hτ
  simp only [aux_sym_1133, of_apply]
  exact congrArg (fun T => T v) h

end Calculus

theorem aux_lem_14097 : aux_decl_702 := by
  intro _ aux_sym_9446 hK1 g p r _ _ _ _ R B hB
  obtain ⟨hopen, h_step_19878, -⟩ := aux_sym_9446 g
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (aux_sym_8611 g × aux_sym_8611 g) ℝ, Q = Matrix.det (Matrix.of fun a b : r =>
      ∑ k, ∑ l, MvPolynomial.C (B k a) * R.Hp k l * MvPolynomial.C (B l b)) := ⟨_, rfl⟩
  have h_step_38667 : ∀ J : AuxNs196 g ℝ,
      MvPolynomial.eval (fun e => J e.1 e.2) Q = (Bᵀ * mvpolyMatrixDef_2 R.Hp J * B).det := by
    intro J
    rw [hQ, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext a b
    simp [Matrix.mul_apply, Finset.sum_mul, mvpolyMatrixDef_2]
    rw [Finset.sum_comm]
  have hpos : ∀ v ∈ aux_sym_7103 g, 0 < (Bᵀ * mvpolyMatrixDef_2 R.Hp (aux_sym_10930 v) * B).det := fun v aux_sym_6589 => by
    have h := (R.pos v aux_sym_6589).conjTranspose_mul_mul_same hB
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.det_pos
  have aux_sym_10215 : ∀ v ∈ aux_sym_7103 g, ∀ i j, AnalyticAt ℝ (fun w => mvpolyMatrixDef_2 R.Hp (aux_sym_10930 w) i j) v :=
    fun v aux_sym_6589 i j => by
      simp only [mvpolyMatrixDef_2, of_apply]
      have h := aux_sym_3368 (E := complexDef_360 g) (fun w e => aux_sym_10930 w e.1 e.2) v (fun e => h_step_19878 e.1 e.2 v aux_sym_6589)
        (R.Hp i j)
      exact h
  have key : ∀ (τ : ℂ → complexDef_360 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ aux_sym_7103 g →
      0 ≤ aux_sym_2369 (fun z => matrixDetLogDef_2 (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (τ z))) B) u ∧
      (aux_sym_2369 (fun z => matrixDetLogDef_2 (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (τ z))) B) u = 0 →
        ∃ C : Matrix r r ℝ, R.aux_sym_9310 (aux_sym_1133 ℝ (fun z => aux_sym_10930 (τ z)) u 1) * B = B * C) := by
    intro τ u hτ hu
    have aux_sym_398 : ∀ᶠ z in 𝓝 u, AnalyticAt ℂ τ z ∧ τ z ∈ aux_sym_7103 g :=
      hτ.eventually_analyticAt.and (hτ.continuousAt.preimage_mem_nhds (hopen.mem_nhds hu))
    have h_step_41477 : ∀ z, AnalyticAt ℂ τ z → τ z ∈ aux_sym_7103 g → ∀ i j,
        AnalyticAt ℝ (fun y => aux_sym_10930 (τ y) i j) z := fun z hz hzs i j =>
      (h_step_19878 i j (τ z) hzs).comp (hz.restrictScalars (𝕜 := ℝ))
    have hAn : matrixDef_329 ℝ (fun z => aux_sym_10930 (τ z)) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact h_step_41477 u hτ hu i j
    have hH : matrixDef_329 ℝ (fun z => mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (τ z))) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact (aux_sym_10215 (τ u) hu i j).comp (hτ.restrictScalars (𝕜 := ℝ))
    have hrel : ∀ᶠ z in 𝓝 u, (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (τ z))).PosDef ∧ ∀ w : ℂ,
        aux_sym_1133 ℝ (fun y => mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (τ y))) z w =
          mvpolyMatrixDef_2 R.Hp (aux_sym_10930 (τ z)) * aux_sym_1133 ℝ (fun y => R.aux_sym_9310 (aux_sym_10930 (τ y))) z (I * w) := by
      filter_upwards [aux_sym_398] with z ⟨hz, hzs⟩
      refine ⟨R.pos _ hzs, fun w => ?_⟩
      have h_step_43703 : DifferentiableAt ℝ τ z := (hz.restrictScalars (𝕜 := ℝ)).differentiableAt
      have hI : fderiv ℝ τ z (I * w) = I • fderiv ℝ τ z w := by
        rw [(hz.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
        simp only [ContinuousLinearMap.coe_restrictScalars']
        rw [← smul_eq_mul, map_smul]
      rw [deriv_eq_lem_19 (fun v => mvpolyMatrixDef_2 R.Hp (aux_sym_10930 v)) τ z w
          (fun i j => (aux_sym_10215 _ hzs i j).differentiableAt) h_step_43703, R.aux_sym_1508 _ hzs,
        eq_of_matrix_linear_map_lem_8 R.aux_sym_9310 (fun y => aux_sym_10930 (τ y)) z (I * w)
          (fun i j => (h_step_41477 z hz hzs i j).differentiableAt),
        deriv_eq_lem_19 aux_sym_10930 τ z (I * w) (fun i j => (h_step_19878 i j _ hzs).differentiableAt) h_step_43703, hI]
    have hK : matrixDef_329 ℝ (fun z => R.aux_sym_9310 (aux_sym_10930 (τ z))) {u} := of_matrix_linear_map_lem R.aux_sym_9310 _ _ hAn
    obtain ⟨h0, h1⟩ := hK1 p r _ _ B u hH hK hrel hB
    refine ⟨h0, fun hl => ?_⟩
    obtain ⟨C, hC⟩ := h1 hl
    refine ⟨C, ?_⟩
    rwa [eq_of_matrix_linear_map_lem_8 R.aux_sym_9310 (fun y => aux_sym_10930 (τ y)) u 1
      (fun i j => (h_step_41477 u hτ hu i j).differentiableAt)] at hC
  refine ⟨⟨fun v aux_sym_6589 => ?_, fun τ u hτ hu => (key τ u hτ hu).1, ?_⟩,
    fun τ u hτ hu hl => (key τ u hτ hu).2 hl⟩
  ·
    have he : (fun w => matrixDetLogDef_2 (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 w)) B) =
        fun w => Real.log (MvPolynomial.eval (fun e => aux_sym_10930 w e.1 e.2) Q) :=
      funext fun w => by rw [h_step_38667]; rfl
    rw [he]
    have hp : 0 < MvPolynomial.eval (fun e => aux_sym_10930 v e.1 e.2) Q := by
      rw [h_step_38667]
      exact hpos v aux_sym_6589
    have h := mvpoly_analytic_lem (E := complexDef_360 g) (σ := aux_sym_8611 g × aux_sym_8611 g) (fun w e => aux_sym_10930 w e.1 e.2) v
      (fun e => h_step_19878 e.1 e.2 v aux_sym_6589) Q
    exact h hp
  ·
    obtain ⟨A, d, hA, aux_sym_7917⟩ := eval_le_lem_15 Q
    have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨Real.log (A + 1) / Real.log 2 + d,
      add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) aux_sym_7560.le) (Nat.cast_nonneg d),
      fun v aux_sym_6589 X hX aux_sym_5952 => ?_⟩
    have h_step_54353 : 0 < X := by linarith
    have hb := aux_sym_7917 (fun e => aux_sym_10930 v e.1 e.2) X (by linarith) (fun e => aux_sym_5952 e.1 e.2)
    rw [h_step_38667] at hb
    have h_step_19400 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    have hA1 : Real.log (A + 1) ≤ Real.log (A + 1) / Real.log 2 * Real.log X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_7560]
      exact mul_le_mul_of_nonneg_left h_step_19400 (Real.log_nonneg (by linarith))
    calc matrixDetLogDef_2 (mvpolyMatrixDef_2 R.Hp (aux_sym_10930 v)) B = Real.log (Bᵀ * mvpolyMatrixDef_2 R.Hp (aux_sym_10930 v) * B).det := rfl
      _ ≤ Real.log ((A + 1) * X ^ d) := by
        refine Real.log_le_log (hpos v aux_sym_6589) ((le_abs_self _).trans (hb.trans ?_))
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_step_54353.le d)
      _ = Real.log (A + 1) + d * Real.log X := by
        rw [Real.log_mul (by linarith) (pow_pos h_step_54353 d).ne', Real.log_pow]
      _ ≤ (Real.log (A + 1) / Real.log 2 + d) * Real.log X := by
        rw [add_mul]
        linarith

end aux_sym_9078.aux_sym_5475
