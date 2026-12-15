module
public import Proofs.MatrixLinear.AbelianHeightsMatrixAbs

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private def contSumDef_14 (u : Fin g → ℂ) : (Fin g → Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ i, ∑ j, (Real.pi * I * u i * u j) •
    ((ContinuousLinearMap.proj j : (Fin g → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.proj i))

private lemma sum_eq_lem_1980 (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    contSumDef_14 u τ = ∑ i, ∑ j, Real.pi * I * u i * u j * τ i j := by
  simp [contSumDef_14]

private lemma matrix_eq_lem_2196 (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    Real.pi * I * (u ⬝ᵥ Matrix.of τ *ᵥ u) = contSumDef_14 u τ := by
  rw [sum_eq_lem_1980]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma matrix_eq_lem_2346 (u : Fin g → ℂ) (D : Matrix (Fin g) (Fin g) ℂ) :
    eval u (matrixDef_804 D) = contSumDef_14 u (Matrix.of.symm D) := by
  rw [sum_eq_lem_1980]
  simp only [matrixDef_804, map_mul, map_sum, eval_C, eval_X, Finset.mul_sum,
    Matrix.of_symm_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private def mvpolyPolyMatrixDef_128 {M : ℕ} (c : CoreArithmeticNs3768 g M) (u : Fin g → ℂ) : ℂ :=
  2 * Real.pi * I * (u ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M)

private lemma matrix_eq_of_mvpoly_poly_lem_18 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Fin g → Fin g → ℂ)
    (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    mvpolyPolyDef_486 M P (Matrix.of τ) c n = eval (matrixSumDef_22 c n) P *
      exp (contSumDef_14 (matrixSumDef_22 c n) τ + mvpolyPolyMatrixDef_128 c (matrixSumDef_22 c n)) := by
  rw [mvpolyPolyDef_486, matrix_eq_lem_2196, mvpolyPolyMatrixDef_128]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_332 (M : ℕ) (P Q : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    mvpolyPolyDef_486 M (P * Q) τ c n =
      eval (matrixSumDef_22 c n) Q * mvpolyPolyDef_486 M P τ c n := by
  simp only [mvpolyPolyDef_486, eval_mul]
  ring

private lemma matrix_eq_of_mvpoly_poly_lem_6 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : CoreArithmeticNs3768 g M)
    (n : Fin g → ℤ) (τ : Fin g → Fin g → ℂ) :
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => mvpolyPolyDef_486 M P (Matrix.of τ) c n)
      (mvpolyPolyDef_486 M P (Matrix.of τ) c n • contSumDef_14 (matrixSumDef_22 c n)) τ := by
  simp_rw [matrix_eq_of_mvpoly_poly_lem_18]
  have := (((contSumDef_14 (matrixSumDef_22 c n)).hasFDerivAt (x := τ)).add_const
    (mvpolyPolyMatrixDef_128 c (matrixSumDef_22 c n))).cexp.const_mul (eval (matrixSumDef_22 c n) P)
  convert this using 1
  rw [smul_smul]

private lemma norm_sum_le_lem_36 (u : Fin g → ℂ) :
    ‖contSumDef_14 u‖ ≤ ∑ i, ∑ j, Real.pi * ‖u i * u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun τ => ?_
  rw [sum_eq_lem_1980, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hτ : ‖τ i j‖ ≤ ‖τ‖ := (norm_le_pi_norm (τ i) j).trans (norm_le_pi_norm τ i)
  calc ‖(Real.pi : ℂ) * I * u i * u j * τ i j‖ = Real.pi * ‖u i * u j‖ * ‖τ i j‖ := by
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        ring
    _ ≤ Real.pi * ‖u i * u j‖ * ‖τ‖ := by gcongr

private lemma norm_sum_le_of_mvpoly_poly_lem (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    ‖mvpolyPolyDef_486 M P τ c n • contSumDef_14 (matrixSumDef_22 c n)‖ ≤
      ∑ i, ∑ j, Real.pi * ‖mvpolyPolyDef_486 M (P * (X i * X j)) τ c n‖ := by
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_lem_36 _) (norm_nonneg _)).trans
    (le_of_eq ?_)
  simp only [Finset.mul_sum, polynomial_rings_eq_of_mvpoly_poly_lem_332, norm_mul, eval_mul, eval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma matrix_sum_eq_of_mvpoly_poly_lem (hS : IsMvpolyPolyMatrixExistsPred70) (M : ℕ)
    (P : MvPolynomial (Fin g) ℂ) (c : CoreArithmeticNs3768 g M) (τ₀ : Fin g → Fin g → ℂ)
    (h_step_hyp_15398 : Matrix.of τ₀ ∈ matrixAbsDef g) :
    Summable (fun n =>
      mvpolyPolyDef_486 M P (Matrix.of τ₀) c n • contSumDef_14 (matrixSumDef_22 c n)) ∧
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => mvpolyPolyDef_1416 M P (Matrix.of τ) c)
      (∑' n, mvpolyPolyDef_486 M P (Matrix.of τ₀) c n • contSumDef_14 (matrixSumDef_22 c n))
      τ₀ := by
  obtain ⟨U, hU, b, hb, h_subset_hyp_30⟩ := hS g M P (Matrix.of τ₀) h_step_hyp_15398
  choose V hV w hw hwV using fun i j : Fin g => hS g M (P * (X i * X j)) (Matrix.of τ₀) h_step_hyp_15398
  have h_step_hyp_24966 : Continuous (Matrix.of : (Fin g → Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ) :=
    continuous_id
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ τ in 𝓝 τ₀, Matrix.of τ ∈ U ∧ ∀ i j, Matrix.of τ ∈ V i j :=
    (h_step_hyp_24966.tendsto τ₀).eventually (Filter.Eventually.and hU
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hV i j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  have hu : Summable fun n => ∑ i, ∑ j, Real.pi * w i j n :=
    summable_sum fun i _ => summable_sum fun j _ => (hw i j).mul_left _
  have hf' : ∀ n τ, τ ∈ Metric.ball τ₀ ε →
      ‖mvpolyPolyDef_486 M P (Matrix.of τ) c n • contSumDef_14 (matrixSumDef_22 c n)‖ ≤
        ∑ i, ∑ j, Real.pi * w i j n :=
    fun n τ hτ => (norm_sum_le_of_mvpoly_poly_lem M P (Matrix.of τ) c n).trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hwV i j _ ((hball τ hτ).2 i j) c n) Real.pi_pos.le)
  have h₀ : τ₀ ∈ Metric.ball τ₀ ε := Metric.mem_ball_self hε
  refine ⟨hu.of_norm_bounded fun n => hf' n τ₀ h₀, ?_⟩
  exact hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball τ₀ ε).isPreconnected (fun n τ _ => matrix_eq_of_mvpoly_poly_lem_6 M P c n τ) hf' h₀
    (hb.of_norm_bounded fun n => h_subset_hyp_30 _ (hball τ₀ h₀).1 c n) h₀

public theorem matrix_has_deriv_mem_lem : IsMatrixLinearEqPred654 := by
  intro hS g M P c
  have hD : ∀ τ ∈ matrixAbsDef g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => mvpolyPolyDef_1416 M P (τ + t • D) c)
        (mvpolyPolyDef_1416 M (P * matrixDef_804 D) τ c) 0 := by
    intro τ hτ D
    have hτ' : Matrix.of (Matrix.of.symm τ) ∈ matrixAbsDef g := by simpa using hτ
    obtain ⟨hsum, hF⟩ := matrix_sum_eq_of_mvpoly_poly_lem hS M P c _ hτ'
    have h_step_hyp_45128 : HasDerivAt (fun t : ℂ => Matrix.of.symm τ + t • Matrix.of.symm D)
        (Matrix.of.symm D) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm D)).const_add
        (Matrix.of.symm τ)
    have hcomp := hF.comp_hasDerivAt_of_eq (x := (0 : ℂ)) h_step_hyp_45128 (by simp)
    have zmodDef_48 := ((ContinuousLinearMap.apply ℂ ℂ (Matrix.of.symm D)).hasSum
      hsum.hasSum).tsum_eq
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul]
      at zmodDef_48
    rw [← zmodDef_48] at hcomp
    convert hcomp using 1
    · funext t
      simp only [Function.comp_apply]
      congr 1
    · unfold mvpolyPolyDef_1416
      refine tsum_congr fun n => ?_
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_332, matrix_eq_lem_2346, mul_comm]
      simp
  refine ⟨fun τ hτ D => (hD τ hτ D).differentiableAt, fun τ hτ => ?_, fun τ hτ => ?_, hD⟩
  · have hτ' : Matrix.of (Matrix.of.symm τ) ∈ matrixAbsDef g := by simpa using hτ
    have hsymm : Continuous
        (Matrix.of.symm : Matrix (Fin g) (Fin g) ℂ → (Fin g → Fin g → ℂ)) := continuous_id
    have := ((matrix_sum_eq_of_mvpoly_poly_lem hS M P c _ hτ').2.continuousAt.comp_of_eq
      hsymm.continuousAt rfl).continuousWithinAt (s := matrixAbsDef g)
    simpa [Function.comp_def] using this
  · exact (matrix_sum_eq_of_mvpoly_poly_lem hS M P c τ hτ).2.differentiableAt.differentiableWithinAt

end Arithmetic2.AbelianHeights
