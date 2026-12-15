import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

section Calculus
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

private lemma mvpoly_poly_eq_lem_776 {σ : Type} (f : E → σ → ℝ) (x : E)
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

private lemma mvpoly_poly_log_eq_lem_6 {σ : Type} (f : E → σ → ℝ) (x : E)
    (hf : ∀ e, AnalyticAt ℝ (fun y => f y e) x) (P : MvPolynomial σ ℝ)
    (hP : 0 < MvPolynomial.eval (f x) P) :
    AnalyticAt ℝ (fun y => Real.log (MvPolynomial.eval (f y) P)) x :=
  AnalyticAt.comp (f := fun y => MvPolynomial.eval (f y) P) (analyticAt_log hP)
    (mvpoly_poly_eq_lem_776 f x hf P)

private lemma mvpoly_poly_supp_le_lem_78 {σ : Type} (P : MvPolynomial σ ℝ) : ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧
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

private lemma sum_eq_of_matrix_lem_62 (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (M : Matrix m n ℝ) (i : m')
    (j : n') : L M i j = ∑ k, ∑ l, M k l * L (single k l 1) i j := by
  conv_lhs => rw [matrix_eq_sum_single M]
  have hs : ∀ k l, single k l (M k l) = M k l • single k l (1 : ℝ) := fun k l => by
    ext a b
    by_cases h : k = a ∧ l = b <;> simp_all
  simp only [hs, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private lemma matrix_linear_eq_of_matrix_lem_104 (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (s : Set E)
    (hF : IsAnalyticMatrixMatrixEqPred ℝ F s) : IsAnalyticMatrixMatrixEqPred ℝ (fun x => L (F x)) s := by
  intro i j x hx
  have he : (fun y => L (F y) i j) = ∑ k, ∑ l, fun y => F y k l * L (single k l 1) i j := by
    ext y
    simp [sum_eq_of_matrix_lem_62 L (F y) i j, Finset.sum_apply]
  rw [he]
  exact Finset.analyticAt_sum _ fun k _ => Finset.analyticAt_sum _ fun l _ =>
    (hF k l x hx).mul analyticAt_const

private lemma matrix_linear_eq_of_diff_matrix_lem_2 (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x) :
    convexMeasureDef_96 ℝ (fun y => L (F y)) x v = L (convexMeasureDef_96 ℝ F x v) := by
  ext i j
  have he : (fun y => L (F y) i j) = fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j :=
    funext fun y => sum_eq_of_matrix_lem_62 L (F y) i j
  have hd : HasFDerivAt (fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j)
      (∑ k, ∑ l, L (single k l 1) i j • fderiv ℝ (fun y => F y k l) x) x :=
    HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => (hF k l).hasFDerivAt.mul_const _
  rw [sum_eq_of_matrix_lem_62 L (convexMeasureDef_96 ℝ F x v) i j]
  simp only [convexMeasureDef_96, of_apply, he, hd.fderiv, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, mul_comm]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma deriv_eq_of_diff_matrix_lem_4 (F : E' → Matrix m n ℝ) (τ : E → E') (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) (τ x)) (hτ : DifferentiableAt ℝ τ x) :
    convexMeasureDef_96 ℝ (fun y => F (τ y)) x v = convexMeasureDef_96 ℝ F (τ x) (fderiv ℝ τ x v) := by
  ext i j
  have h := fderiv_comp x (hF i j) hτ
  simp only [convexMeasureDef_96, of_apply]
  exact congrArg (fun T => T v) h

end Calculus

theorem matrix_linear_eq_lem_5974 : convex_measure_eq_lem_3546 := by
  intro _ val_fld_5744 hK1 g p r _ _ _ _ R B hB
  obtain ⟨hopen, h_lt_hyp_794, -⟩ := val_fld_5744 g
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) ℝ, Q = Matrix.det (Matrix.of fun a b : r =>
      ∑ k, ∑ l, MvPolynomial.C (B k a) * R.Hp k l * MvPolynomial.C (B l b)) := ⟨_, rfl⟩
  have h_step_hyp_43764 : ∀ J : AbelianHeightsNs14 g ℝ,
      MvPolynomial.eval (fun e => J e.1 e.2) Q = (Bᵀ * mvpolyPolyMatrixDef_12 R.Hp J * B).det := by
    intro J
    rw [hQ, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext a b
    simp [Matrix.mul_apply, Finset.sum_mul, mvpolyPolyMatrixDef_12]
    rw [Finset.sum_comm]
  have hpos : ∀ v ∈ ArtinGaloisNs2080 g, 0 < (Bᵀ * mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 v) * B).det := fun v core_arithmetic_eq_lem_15176 => by
    have h := (R.pos v core_arithmetic_eq_lem_15176).conjTranspose_mul_mul_same hB
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.det_pos
  have mvpoly_poly_log_height_exists_lem_14 : ∀ v ∈ ArtinGaloisNs2080 g, ∀ i j, AnalyticAt ℝ (fun w => mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 w) i j) v :=
    fun v core_arithmetic_eq_lem_15176 i j => by
      simp only [mvpolyPolyMatrixDef_12, of_apply]
      have h := mvpoly_poly_eq_lem_776 (E := complexAnalyticDef_90 g) (fun w e => IsAbsExistsPred380 w e.1 e.2) v (fun e => h_lt_hyp_794 e.1 e.2 v core_arithmetic_eq_lem_15176)
        (R.Hp i j)
      exact h
  have key : ∀ (τ : ℂ → complexAnalyticDef_90 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ ArtinGaloisNs2080 g →
      0 ≤ derivDef_38 (fun z => detLogMatrixDef (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (τ z))) B) u ∧
      (derivDef_38 (fun z => detLogMatrixDef (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (τ z))) B) u = 0 →
        ∃ C : Matrix r r ℝ, R.matrix_fld_24 (convexMeasureDef_96 ℝ (fun z => IsAbsExistsPred380 (τ z)) u 1) * B = B * C) := by
    intro τ u hτ hu
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ z in 𝓝 u, AnalyticAt ℂ τ z ∧ τ z ∈ ArtinGaloisNs2080 g :=
      hτ.eventually_analyticAt.and (hτ.continuousAt.preimage_mem_nhds (hopen.mem_nhds hu))
    have h_mem_hyp_3202 : ∀ z, AnalyticAt ℂ τ z → τ z ∈ ArtinGaloisNs2080 g → ∀ i j,
        AnalyticAt ℝ (fun y => IsAbsExistsPred380 (τ y) i j) z := fun z hz hzs i j =>
      (h_lt_hyp_794 i j (τ z) hzs).comp (hz.restrictScalars (𝕜 := ℝ))
    have hAn : IsAnalyticMatrixMatrixEqPred ℝ (fun z => IsAbsExistsPred380 (τ z)) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact h_mem_hyp_3202 u hτ hu i j
    have hH : IsAnalyticMatrixMatrixEqPred ℝ (fun z => mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (τ z))) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact (mvpoly_poly_log_height_exists_lem_14 (τ u) hu i j).comp (hτ.restrictScalars (𝕜 := ℝ))
    have hrel : ∀ᶠ z in 𝓝 u, (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (τ z))).PosDef ∧ ∀ w : ℂ,
        convexMeasureDef_96 ℝ (fun y => mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (τ y))) z w =
          mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (τ z)) * convexMeasureDef_96 ℝ (fun y => R.matrix_fld_24 (IsAbsExistsPred380 (τ y))) z (I * w) := by
      filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with z ⟨hz, hzs⟩
      refine ⟨R.pos _ hzs, fun w => ?_⟩
      have h_diff_hyp_86 : DifferentiableAt ℝ τ z := (hz.restrictScalars (𝕜 := ℝ)).differentiableAt
      have hI : fderiv ℝ τ z (I * w) = I • fderiv ℝ τ z w := by
        rw [(hz.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
        simp only [ContinuousLinearMap.coe_restrictScalars']
        rw [← smul_eq_mul, map_smul]
      rw [deriv_eq_of_diff_matrix_lem_4 (fun v => mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 v)) τ z w
          (fun i j => (mvpoly_poly_log_height_exists_lem_14 _ hzs i j).differentiableAt) h_diff_hyp_86, R.deriv_sum_eq_of_coeff_lem _ hzs,
        matrix_linear_eq_of_diff_matrix_lem_2 R.matrix_fld_24 (fun y => IsAbsExistsPred380 (τ y)) z (I * w)
          (fun i j => (h_mem_hyp_3202 z hz hzs i j).differentiableAt),
        deriv_eq_of_diff_matrix_lem_4 IsAbsExistsPred380 τ z (I * w) (fun i j => (h_lt_hyp_794 i j _ hzs).differentiableAt) h_diff_hyp_86, hI]
    have hK : IsAnalyticMatrixMatrixEqPred ℝ (fun z => R.matrix_fld_24 (IsAbsExistsPred380 (τ z))) {u} := matrix_linear_eq_of_matrix_lem_104 R.matrix_fld_24 _ _ hAn
    obtain ⟨h0, h1⟩ := hK1 p r _ _ B u hH hK hrel hB
    refine ⟨h0, fun hl => ?_⟩
    obtain ⟨C, hC⟩ := h1 hl
    refine ⟨C, ?_⟩
    rwa [matrix_linear_eq_of_diff_matrix_lem_2 R.matrix_fld_24 (fun y => IsAbsExistsPred380 (τ y)) u 1
      (fun i j => (h_mem_hyp_3202 u hτ hu i j).differentiableAt)] at hC
  refine ⟨⟨fun v core_arithmetic_eq_lem_15176 => ?_, fun τ u hτ hu => (key τ u hτ hu).1, ?_⟩,
    fun τ u hτ hu hl => (key τ u hτ hu).2 hl⟩
  ·
    have he : (fun w => detLogMatrixDef (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 w)) B) =
        fun w => Real.log (MvPolynomial.eval (fun e => IsAbsExistsPred380 w e.1 e.2) Q) :=
      funext fun w => by rw [h_step_hyp_43764]; rfl
    rw [he]
    have hp : 0 < MvPolynomial.eval (fun e => IsAbsExistsPred380 v e.1 e.2) Q := by
      rw [h_step_hyp_43764]
      exact hpos v core_arithmetic_eq_lem_15176
    have h := mvpoly_poly_log_eq_lem_6 (E := complexAnalyticDef_90 g) (σ := PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) (fun w e => IsAbsExistsPred380 w e.1 e.2) v
      (fun e => h_lt_hyp_794 e.1 e.2 v core_arithmetic_eq_lem_15176) Q
    exact h hp
  ·
    obtain ⟨A, d, hA, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := mvpoly_poly_supp_le_lem_78 Q
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨Real.log (A + 1) / Real.log 2 + d,
      add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) polynomial_rings_mem_of_mvpoly_poly_lem_170.le) (Nat.cast_nonneg d),
      fun v core_arithmetic_eq_lem_15176 X hX matrix_eq_zero_lem_168 => ?_⟩
    have h_step_hyp_61424 : 0 < X := by linarith
    have hb := supp_coeff_le_of_mvpoly_poly_lem_80 (fun e => IsAbsExistsPred380 v e.1 e.2) X (by linarith) (fun e => matrix_eq_zero_lem_168 e.1 e.2)
    rw [h_step_hyp_43764] at hb
    have h_log_le_hyp_386 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    have hA1 : Real.log (A + 1) ≤ Real.log (A + 1) / Real.log 2 * Real.log X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ polynomial_rings_mem_of_mvpoly_poly_lem_170]
      exact mul_le_mul_of_nonneg_left h_log_le_hyp_386 (Real.log_nonneg (by linarith))
    calc detLogMatrixDef (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 v)) B = Real.log (Bᵀ * mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 v) * B).det := rfl
      _ ≤ Real.log ((A + 1) * X ^ d) := by
        refine Real.log_le_log (hpos v core_arithmetic_eq_lem_15176) ((le_abs_self _).trans (hb.trans ?_))
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_step_hyp_61424.le d)
      _ = Real.log (A + 1) + d * Real.log X := by
        rw [Real.log_mul (by linarith) (pow_pos h_step_hyp_61424 d).ne', Real.log_pow]
      _ ≤ (Real.log (A + 1) / Real.log 2 + d) * Real.log X := by
        rw [add_mul]
        linarith

end MatrixLinearNs2372.MatrixLinearNs1428
