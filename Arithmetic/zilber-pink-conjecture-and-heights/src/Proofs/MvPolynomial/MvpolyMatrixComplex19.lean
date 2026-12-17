module
public import Proofs.Convex.ConvexMvpolyPoly7

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private def complexSumDef_62 (u : Fin g → ℂ) : (Fin g → Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ i, ∑ j, (Real.pi * I * u i * u j) •
    ((ContinuousLinearMap.proj j : (Fin g → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.proj i))

private lemma sum_eq_of_complex_lem_73 (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    complexSumDef_62 u τ = ∑ i, ∑ j, Real.pi * I * u i * u j * τ i j := by
  simp [complexSumDef_62]

private lemma matrix_eq_of_complex_lem_17 (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    Real.pi * I * (u ⬝ᵥ Matrix.of τ *ᵥ u) = complexSumDef_62 u τ := by
  rw [sum_eq_of_complex_lem_73]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma matrix_eval_eq_of_complex_lem (u : Fin g → ℂ) (D : Matrix (Fin g) (Fin g) ℂ) :
    eval u (complexDef_536 D) = complexSumDef_62 u (Matrix.of.symm D) := by
  rw [sum_eq_of_complex_lem_73]
  simp only [complexDef_536, map_mul, map_sum, eval_C, eval_X, Finset.mul_sum,
    Matrix.of_symm_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private def complexDef_514 {M : ℕ} (c : aux_sym_10374 g M) (u : Fin g → ℂ) : ℂ :=
  2 * Real.pi * I * (u ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M)

private lemma matrix_exp_eq_of_mvpoly_lem (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Fin g → Fin g → ℂ)
    (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    mvpolyMatrixComplexDef_17 M P (Matrix.of τ) c n = eval (aux_sym_7467 c n) P *
      exp (complexSumDef_62 (aux_sym_7467 c n) τ + complexDef_514 c (aux_sym_7467 c n)) := by
  rw [mvpolyMatrixComplexDef_17, matrix_eq_of_complex_lem_17, complexDef_514]

private lemma eval_of_mvpoly_matrix_lem (M : ℕ) (P Q : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    mvpolyMatrixComplexDef_17 M (P * Q) τ c n =
      eval (aux_sym_7467 c n) Q * mvpolyMatrixComplexDef_17 M P τ c n := by
  simp only [mvpolyMatrixComplexDef_17, eval_mul]
  ring

private lemma matrix_complex_of_mvpoly_lem_2 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : aux_sym_10374 g M)
    (n : Fin g → ℤ) (τ : Fin g → Fin g → ℂ) :
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => mvpolyMatrixComplexDef_17 M P (Matrix.of τ) c n)
      (mvpolyMatrixComplexDef_17 M P (Matrix.of τ) c n • complexSumDef_62 (aux_sym_7467 c n)) τ := by
  simp_rw [matrix_exp_eq_of_mvpoly_lem]
  have := (((complexSumDef_62 (aux_sym_7467 c n)).hasFDerivAt (x := τ)).add_const
    (complexDef_514 c (aux_sym_7467 c n))).cexp.const_mul (eval (aux_sym_7467 c n) P)
  convert this using 1
  rw [smul_smul]

private lemma norm_sum_le_of_complex_lem_10 (u : Fin g → ℂ) :
    ‖complexSumDef_62 u‖ ≤ ∑ i, ∑ j, Real.pi * ‖u i * u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun τ => ?_
  rw [sum_eq_of_complex_lem_73, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hτ : ‖τ i j‖ ≤ ‖τ‖ := (norm_le_pi_norm (τ i) j).trans (norm_le_pi_norm τ i)
  calc ‖(Real.pi : ℂ) * I * u i * u j * τ i j‖ = Real.pi * ‖u i * u j‖ * ‖τ i j‖ := by
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        ring
    _ ≤ Real.pi * ‖u i * u j‖ * ‖τ‖ := by gcongr

private lemma norm_sum_le_of_mvpoly_lem (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    ‖mvpolyMatrixComplexDef_17 M P τ c n • complexSumDef_62 (aux_sym_7467 c n)‖ ≤
      ∑ i, ∑ j, Real.pi * ‖mvpolyMatrixComplexDef_17 M (P * (X i * X j)) τ c n‖ := by
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_complex_lem_10 _) (norm_nonneg _)).trans
    (le_of_eq ?_)
  simp only [Finset.mul_sum, eval_of_mvpoly_matrix_lem, norm_mul, eval_mul, eval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma matrix_complex_of_mvpoly_lem (hS : mvpolyMatrixComplexDef_25) (M : ℕ)
    (P : MvPolynomial (Fin g) ℂ) (c : aux_sym_10374 g M) (τ₀ : Fin g → Fin g → ℂ)
    (h_step_13602 : Matrix.of τ₀ ∈ matrixComplexDef_18 g) :
    Summable (fun n =>
      mvpolyMatrixComplexDef_17 M P (Matrix.of τ₀) c n • complexSumDef_62 (aux_sym_7467 c n)) ∧
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => mvpolyMatrixComplexDef_55 M P (Matrix.of τ) c)
      (∑' n, mvpolyMatrixComplexDef_17 M P (Matrix.of τ₀) c n • complexSumDef_62 (aux_sym_7467 c n))
      τ₀ := by
  obtain ⟨U, hU, b, hb, h_step_5851⟩ := hS g M P (Matrix.of τ₀) h_step_13602
  choose V hV w hw hwV using fun i j : Fin g => hS g M (P * (X i * X j)) (Matrix.of τ₀) h_step_13602
  have h_step_22105 : Continuous (Matrix.of : (Fin g → Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ) :=
    continuous_id
  have aux_sym_398 : ∀ᶠ τ in 𝓝 τ₀, Matrix.of τ ∈ U ∧ ∀ i j, Matrix.of τ ∈ V i j :=
    (h_step_22105.tendsto τ₀).eventually (Filter.Eventually.and hU
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hV i j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 aux_sym_398
  have hu : Summable fun n => ∑ i, ∑ j, Real.pi * w i j n :=
    summable_sum fun i _ => summable_sum fun j _ => (hw i j).mul_left _
  have hf' : ∀ n τ, τ ∈ Metric.ball τ₀ ε →
      ‖mvpolyMatrixComplexDef_17 M P (Matrix.of τ) c n • complexSumDef_62 (aux_sym_7467 c n)‖ ≤
        ∑ i, ∑ j, Real.pi * w i j n :=
    fun n τ hτ => (norm_sum_le_of_mvpoly_lem M P (Matrix.of τ) c n).trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hwV i j _ ((hball τ hτ).2 i j) c n) Real.pi_pos.le)
  have h₀ : τ₀ ∈ Metric.ball τ₀ ε := Metric.mem_ball_self hε
  refine ⟨hu.of_norm_bounded fun n => hf' n τ₀ h₀, ?_⟩
  exact hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball τ₀ ε).isPreconnected (fun n τ _ => matrix_complex_of_mvpoly_lem_2 M P c n τ) hf' h₀
    (hb.of_norm_bounded fun n => h_step_5851 _ (hball τ₀ h₀).1 c n) h₀

public theorem aux_lem_6690 : auxDef_5025 := by
  intro hS g M P c
  have hD : ∀ τ ∈ matrixComplexDef_18 g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => mvpolyMatrixComplexDef_55 M P (τ + t • D) c)
        (mvpolyMatrixComplexDef_55 M (P * complexDef_536 D) τ c) 0 := by
    intro τ hτ D
    have hτ' : Matrix.of (Matrix.of.symm τ) ∈ matrixComplexDef_18 g := by simpa using hτ
    obtain ⟨hsum, hF⟩ := matrix_complex_of_mvpoly_lem hS M P c _ hτ'
    have h_step_39849 : HasDerivAt (fun t : ℂ => Matrix.of.symm τ + t • Matrix.of.symm D)
        (Matrix.of.symm D) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm D)).const_add
        (Matrix.of.symm τ)
    have hcomp := hF.comp_hasDerivAt_of_eq (x := (0 : ℂ)) h_step_39849 (by simp)
    have aux_sym_1515 := ((ContinuousLinearMap.apply ℂ ℂ (Matrix.of.symm D)).hasSum
      hsum.hasSum).tsum_eq
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul]
      at aux_sym_1515
    rw [← aux_sym_1515] at hcomp
    convert hcomp using 1
    · funext t
      simp only [Function.comp_apply]
      congr 1
    · unfold mvpolyMatrixComplexDef_55
      refine tsum_congr fun n => ?_
      rw [eval_of_mvpoly_matrix_lem, matrix_eval_eq_of_complex_lem, mul_comm]
      simp
  refine ⟨fun τ hτ D => (hD τ hτ D).differentiableAt, fun τ hτ => ?_, fun τ hτ => ?_, hD⟩
  · have hτ' : Matrix.of (Matrix.of.symm τ) ∈ matrixComplexDef_18 g := by simpa using hτ
    have hsymm : Continuous
        (Matrix.of.symm : Matrix (Fin g) (Fin g) ℂ → (Fin g → Fin g → ℂ)) := continuous_id
    have := ((matrix_complex_of_mvpoly_lem hS M P c _ hτ').2.continuousAt.comp_of_eq
      hsymm.continuousAt rfl).continuousWithinAt (s := matrixComplexDef_18 g)
    simpa [Function.comp_def] using this
  · exact (matrix_complex_of_mvpoly_lem hS M P c τ hτ).2.differentiableAt.differentiableWithinAt

end aux_sym_5167.aux_sym_6953
