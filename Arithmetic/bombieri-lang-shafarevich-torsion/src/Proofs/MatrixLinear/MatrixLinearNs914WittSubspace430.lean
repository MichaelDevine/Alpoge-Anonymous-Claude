import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs842.MatrixLinearNs914

variable {N k : ℕ}

def wittSubspaceDef_430 (B : Fin k → Space2 N) : Space2 (Fintype.card (Fin k → Fin N)) :=
  fun m => mvpolyPolyMvpolyDef B ((Fintype.equivFin (Fin k → Fin N)).symm m)

private lemma norm_iff_lem_70 (B : Fin k → Space2 N) : matrixNormSumDef (wittSubspaceDef_430 B) = matrixNormSumDef (mvpolyPolyMvpolyDef B) := by
  unfold matrixNormSumDef wittSubspaceDef_430
  exact Equiv.sum_comp (Fintype.equivFin (Fin k → Fin N)).symm (fun α => ‖mvpolyPolyMvpolyDef B α‖ ^ 2)

private lemma lin_indep_iff_lem_6 {ι : Type} [Fintype ι] (v : ι → ℂ) : matrixNormSumDef v = 0 ↔ v = 0 := by
  unfold matrixNormSumDef
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)]
  constructor
  · intro h
    funext i
    simpa using h i (Finset.mem_univ i)
  · rintro rfl i _
    simp

theorem lin_indep_iff_lem_2 (hG : CoreArithmeticStruct482) (B : Fin k → Space2 N) : wittSubspaceDef_430 B ≠ 0 ↔ LinearIndependent ℂ B := by
  obtain ⟨h1, h2, -⟩ := (hG N k).1 B
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hg : 0 ≤ matrixMatrixDef_4 B := by
    have : 0 ≤ matrixNormSumDef (mvpolyPolyMvpolyDef B) := Finset.sum_nonneg fun _ _ => by positivity
    rw [← h1] at this
    exact (mul_nonneg_iff_of_pos_left hk).mp this
  rw [← h2, Ne, ← lin_indep_iff_lem_6, norm_iff_lem_70, ← h1, mul_eq_zero]
  constructor
  · intro h
    rcases lt_or_eq_of_le hg with hlt | heq
    · exact hlt
    · exact absurd (Or.inr heq.symm) h
  · rintro h (h0 | h0)
    · exact hk.ne' h0
    · exact h.ne' h0

private lemma matrix_linear_eq_lem_1160 {B : ℂ → Fin k → Space2 N} {z : ℂ} (hB : AnalyticAt ℂ B z) (α : Fin k → Fin N) :
    AnalyticAt ℂ (fun t => mvpolyPolyMvpolyDef (B t) α) z := by
  have he : ∀ a i, AnalyticAt ℂ (fun t => B t a i) z := fun a i =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hB a) i
  unfold mvpolyPolyMvpolyDef
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine (Finset.univ.analyticAt_fun_sum fun σ _ => ?_)
  exact analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun i _ => he _ _)

theorem matrix_linear_eq_lem_8348 {B : ℂ → Fin k → Space2 N} {z : ℂ} (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun t => wittSubspaceDef_430 (B t)) z :=
  analyticAt_pi_iff.mpr fun _ => matrix_linear_eq_lem_1160 hB _

theorem deriv_log_eq_of_lin_indep_lem (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) {B : ℂ → Fin k → Space2 N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hli : LinearIndependent ℂ (B z)) :
    derivDef_60 (fun t => Real.log (matrixMatrixDef_4 (B t))) z 1 = matrixNormDef (wittSubspaceDef_430 (B z)) (deriv (fun t => wittSubspaceDef_430 (B t)) z) := by
  set g := fun t => wittSubspaceDef_430 (B t) with h_step_hyp_44526
  have hga : AnalyticAt ℂ g z := matrix_linear_eq_lem_8348 hB
  have h_ne_zero_hyp_186 : g z ≠ 0 := (lin_indep_iff_lem_2 hG _).mpr hli
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝 z, g t ≠ 0 := hga.continuousAt.eventually_ne h_ne_zero_hyp_186
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have heq : (fun t => Real.log (matrixMatrixDef_4 (B t))) =ᶠ[𝓝 z]
      fun t => Real.log (matrixNormSumDef (g t)) - Real.log k.factorial := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with t ht
    have h1 := ((hG N k).1 (B t)).1
    have hn : matrixNormSumDef (g t) ≠ 0 := fun h => ht ((lin_indep_iff_lem_6 _).mp h)
    rw [← Real.log_div hn hk, h_step_hyp_44526]
    dsimp only
    rw [norm_iff_lem_70, ← h1]
    field_simp
  have hsub : fderiv ℝ (fun t => Real.log (matrixNormSumDef (g t)) - Real.log k.factorial) =
      fderiv ℝ (fun t => Real.log (matrixNormSumDef (g t))) := funext fun x => fderiv_sub_const _
  have h_le_hyp_790 : derivDef_60 (fun t => Real.log (matrixMatrixDef_4 (B t))) z 1 = derivDef_60 (fun t => Real.log (matrixNormSumDef (g t))) z 1 := by
    unfold derivDef_60
    rw [(heq.fderiv (𝕜 := ℝ)).fderiv_eq, hsub]
  have h_step_hyp_41780 : ContDiff ℝ 2 (fun w : Space2 (Fintype.card (Fin k → Fin N)) => matrixNormSumDef w) := by
    unfold matrixNormSumDef
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hnz : matrixNormSumDef (g z) ≠ 0 := fun h => h_ne_zero_hyp_186 ((lin_indep_iff_lem_6 _).mp h)
  have hcd : ContDiffAt ℝ 2 (fun w : Space2 (Fintype.card (Fin k → Fin N)) => Real.log (matrixNormSumDef w)) (g z) :=
    (Real.contDiffAt_log.mpr hnz).comp (g z) h_step_hyp_41780.contDiffAt
  rw [h_le_hyp_790]
  have hchain := hL.2.1 ℂ (Space2 (Fintype.card (Fin k → Fin N))) (fun w => Real.log (matrixNormSumDef w)) g z 1 hcd hga
  exact hchain.trans ((((hG _ 0).2 (g z) h_ne_zero_hyp_186).2 (deriv g z)).1)

private lemma matrix_det_eq_of_submodule_lem_2 {B B' : Fin k → Space2 N} (h : ∀ a, B' a ∈ Submodule.span ℂ (Set.range B)) :
    ∃ M : Matrix (Fin k) (Fin k) ℂ, ∀ β, mvpolyPolyMvpolyDef B' β = M.det * mvpolyPolyMvpolyDef B β := by
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h a)
  refine ⟨Matrix.of M, fun β => ?_⟩
  unfold mvpolyPolyMvpolyDef
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp [Matrix.mul_apply, ← hM a, Finset.sum_apply]

theorem deriv_eq_of_lin_indep_submodule_lem (hG : CoreArithmeticStruct482) {B B' : ℂ → Fin k → Space2 N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hB' : AnalyticAt ℂ B' z) (hli : LinearIndependent ℂ (B z)) (h_lin_indep_hyp_58 : LinearIndependent ℂ (B' z))
    (h_mem_hyp_2074 : ∀ᶠ t in 𝓝 z, ∀ a, B' t a ∈ Submodule.span ℂ (Set.range (B t))) :
    matrixNormDef (wittSubspaceDef_430 (B z)) (deriv (fun t => wittSubspaceDef_430 (B t)) z) =
      matrixNormDef (wittSubspaceDef_430 (B' z)) (deriv (fun t => wittSubspaceDef_430 (B' t)) z) := by
  set g := fun t => wittSubspaceDef_430 (B t) with h_step_hyp_44526
  set g' := fun t => wittSubspaceDef_430 (B' t) with h_step_hyp_35638
  have hga : AnalyticAt ℂ g z := matrix_linear_eq_lem_8348 hB
  have h_ne_zero_hyp_186 : g z ≠ 0 := (lin_indep_iff_lem_2 hG _).mpr hli
  have h_ne_zero_hyp_464 : g' z ≠ 0 := (lin_indep_iff_lem_2 hG _).mpr h_lin_indep_hyp_58
  obtain ⟨m, hm0⟩ := Function.ne_iff.mp h_ne_zero_hyp_186
  have hm : g z m ≠ 0 := by simpa using hm0
  have abs_eq_lem_1044 : AnalyticAt ℂ (fun t => g t m) z := matrix_linear_eq_lem_1160 hB _
  have h_step_hyp_56182 : AnalyticAt ℂ (fun t => g' t m) z := matrix_linear_eq_lem_1160 hB' _
  set r := fun t => g' t m / g t m with h_step_hyp_7974
  have hra : AnalyticAt ℂ r z := h_step_hyp_56182.div abs_eq_lem_1044 hm
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝 z, g t m ≠ 0 := abs_eq_lem_1044.continuousAt.eventually_ne hm
  have h_norm_hyp_92 : g' =ᶠ[𝓝 z] fun t => r t • g t := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, h_mem_hyp_2074] with t ht hs
    obtain ⟨M, hM⟩ := matrix_det_eq_of_submodule_lem_2 hs
    have diff_det_eq_of_matrix_lem_6 : M.det = r t := by
      have h0 := hM ((Fintype.equivFin _).symm m)
      rw [h_step_hyp_7974]
      dsimp only
      rw [eq_div_iff ht]
      exact h0.symm
    funext β
    simp only [Pi.smul_apply, smul_eq_mul, h_step_hyp_44526, h_step_hyp_35638, wittSubspaceDef_430]
    rw [hM, diff_det_eq_of_matrix_lem_6]
  have hd : deriv g' z = r z • deriv g z + deriv r z • g z := by
    rw [h_norm_hyp_92.deriv_eq]
    exact deriv_fun_smul hra.differentiableAt hga.differentiableAt
  have hz : g' z = r z • g z := h_norm_hyp_92.eq_of_nhds
  have h_ne_zero_hyp_1034 : r z ≠ 0 := by
    intro h0
    apply h_ne_zero_hyp_464
    rw [hz, h0, zero_smul]
  show matrixNormDef (g z) (deriv g z) = matrixNormDef (g' z) (deriv g' z)
  rw [hd, hz]
  exact ((((hG _ 0).2 (g z) h_ne_zero_hyp_186).2 (deriv g z)).2.2.2 (r z) (deriv r z) h_ne_zero_hyp_1034).symm

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs842.MatrixLinearNs914
