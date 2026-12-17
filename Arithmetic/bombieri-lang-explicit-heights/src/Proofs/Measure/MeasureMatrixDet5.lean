import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2117.MeasureMatrixNs17

variable {N k : ℕ}

def aux_decl_650 (B : Fin k → AuxStruct22 N) : AuxStruct22 (Fintype.card (Fin k → Fin N)) :=
  fun m => aux_sym_14 B ((Fintype.equivFin (Fin k → Fin N)).symm m)

private lemma aux_eq_lem_10589 (B : Fin k → AuxStruct22 N) : aux_sym_1914 (aux_decl_650 B) = aux_sym_1914 (aux_sym_14 B) := by
  unfold aux_sym_1914 aux_decl_650
  exact Equiv.sum_comp (Fintype.equivFin (Fin k → Fin N)).symm (fun α => ‖aux_sym_14 B α‖ ^ 2)

private lemma iff_of_complex_lem_47 {ι : Type} [Fintype ι] (v : ι → ℂ) : aux_sym_1914 v = 0 ↔ v = 0 := by
  unfold aux_sym_1914
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)]
  constructor
  · intro h
    funext i
    simpa using h i (Finset.mem_univ i)
  · rintro rfl i _
    simp

theorem lin_indep_complex_iff_lem (hG : sum_aux_7) (B : Fin k → AuxStruct22 N) : aux_decl_650 B ≠ 0 ↔ LinearIndependent ℂ B := by
  obtain ⟨h1, h2, -⟩ := (hG N k).1 B
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hg : 0 ≤ aux_decl_156 B := by
    have : 0 ≤ aux_sym_1914 (aux_sym_14 B) := Finset.sum_nonneg fun _ _ => by positivity
    rw [← h1] at this
    exact (mul_nonneg_iff_of_pos_left hk).mp this
  rw [← h2, Ne, ← iff_of_complex_lem_47, aux_eq_lem_10589, ← h1, mul_eq_zero]
  constructor
  · intro h
    rcases lt_or_eq_of_le hg with hlt | heq
    · exact hlt
    · exact absurd (Or.inr heq.symm) h
  · rintro h (h0 | h0)
    · exact hk.ne' h0
    · exact h.ne' h0

private lemma complex_analytic_lem_13 {B : ℂ → Fin k → AuxStruct22 N} {z : ℂ} (hB : AnalyticAt ℂ B z) (α : Fin k → Fin N) :
    AnalyticAt ℂ (fun t => aux_sym_14 (B t) α) z := by
  have he : ∀ a i, AnalyticAt ℂ (fun t => B t a i) z := fun a i =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hB a) i
  unfold aux_sym_14
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine (Finset.univ.analyticAt_fun_sum fun σ _ => ?_)
  exact analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun i _ => he _ _)

theorem complex_analytic_lem_86 {B : ℂ → Fin k → AuxStruct22 N} {z : ℂ} (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun t => aux_decl_650 (B t)) z :=
  analyticAt_pi_iff.mpr fun _ => complex_analytic_lem_13 hB _

theorem deriv_log_eq_of_lin_indep_lem (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) {B : ℂ → Fin k → AuxStruct22 N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hli : LinearIndependent ℂ (B z)) :
    aux_sym_3547 (fun t => Real.log (aux_decl_156 (B t))) z 1 = aux_decl_566 (aux_decl_650 (B z)) (deriv (fun t => aux_decl_650 (B t)) z) := by
  set g := fun t => aux_decl_650 (B t) with h_step_39327
  have hga : AnalyticAt ℂ g z := complex_analytic_lem_86 hB
  have h_step_5611 : g z ≠ 0 := (lin_indep_complex_iff_lem hG _).mpr hli
  have aux_sym_398 : ∀ᶠ t in 𝓝 z, g t ≠ 0 := hga.continuousAt.eventually_ne h_step_5611
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have heq : (fun t => Real.log (aux_decl_156 (B t))) =ᶠ[𝓝 z]
      fun t => Real.log (aux_sym_1914 (g t)) - Real.log k.factorial := by
    filter_upwards [aux_sym_398] with t ht
    have h1 := ((hG N k).1 (B t)).1
    have hn : aux_sym_1914 (g t) ≠ 0 := fun h => ht ((iff_of_complex_lem_47 _).mp h)
    rw [← Real.log_div hn hk, h_step_39327]
    dsimp only
    rw [aux_eq_lem_10589, ← h1]
    field_simp
  have hsub : fderiv ℝ (fun t => Real.log (aux_sym_1914 (g t)) - Real.log k.factorial) =
      fderiv ℝ (fun t => Real.log (aux_sym_1914 (g t))) := funext fun x => fderiv_sub_const _
  have h_step_2902 : aux_sym_3547 (fun t => Real.log (aux_decl_156 (B t))) z 1 = aux_sym_3547 (fun t => Real.log (aux_sym_1914 (g t))) z 1 := by
    unfold aux_sym_3547
    rw [(heq.fderiv (𝕜 := ℝ)).fderiv_eq, hsub]
  have h_step_36865 : ContDiff ℝ 2 (fun w : AuxStruct22 (Fintype.card (Fin k → Fin N)) => aux_sym_1914 w) := by
    unfold aux_sym_1914
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hnz : aux_sym_1914 (g z) ≠ 0 := fun h => h_step_5611 ((iff_of_complex_lem_47 _).mp h)
  have hcd : ContDiffAt ℝ 2 (fun w : AuxStruct22 (Fintype.card (Fin k → Fin N)) => Real.log (aux_sym_1914 w)) (g z) :=
    (Real.contDiffAt_log.mpr hnz).comp (g z) h_step_36865.contDiffAt
  rw [h_step_2902]
  have hchain := hL.2.1 ℂ (AuxStruct22 (Fintype.card (Fin k → Fin N))) (fun w => Real.log (aux_sym_1914 w)) g z 1 hcd hga
  exact hchain.trans ((((hG _ 0).2 (g z) h_step_5611).2 (deriv g z)).1)

private lemma matrix_det_eq_of_submodule_lem_2 {B B' : Fin k → AuxStruct22 N} (h : ∀ a, B' a ∈ Submodule.span ℂ (Set.range B)) :
    ∃ M : Matrix (Fin k) (Fin k) ℂ, ∀ β, aux_sym_14 B' β = M.det * aux_sym_14 B β := by
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h a)
  refine ⟨Matrix.of M, fun β => ?_⟩
  unfold aux_sym_14
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp [Matrix.mul_apply, ← hM a, Finset.sum_apply]

theorem deriv_of_submodule_lin_indep_lem (hG : sum_aux_7) {B B' : ℂ → Fin k → AuxStruct22 N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hB' : AnalyticAt ℂ B' z) (hli : LinearIndependent ℂ (B z)) (h_step_21558 : LinearIndependent ℂ (B' z))
    (h_step_26873 : ∀ᶠ t in 𝓝 z, ∀ a, B' t a ∈ Submodule.span ℂ (Set.range (B t))) :
    aux_decl_566 (aux_decl_650 (B z)) (deriv (fun t => aux_decl_650 (B t)) z) =
      aux_decl_566 (aux_decl_650 (B' z)) (deriv (fun t => aux_decl_650 (B' t)) z) := by
  set g := fun t => aux_decl_650 (B t) with h_step_39327
  set g' := fun t => aux_decl_650 (B' t) with h_step_31442
  have hga : AnalyticAt ℂ g z := complex_analytic_lem_86 hB
  have h_step_5611 : g z ≠ 0 := (lin_indep_complex_iff_lem hG _).mpr hli
  have h_step_13859 : g' z ≠ 0 := (lin_indep_complex_iff_lem hG _).mpr h_step_21558
  obtain ⟨m, hm0⟩ := Function.ne_iff.mp h_step_5611
  have hm : g z m ≠ 0 := by simpa using hm0
  have aux_sym_7610 : AnalyticAt ℂ (fun t => g t m) z := complex_analytic_lem_13 hB _
  have h_step_49739 : AnalyticAt ℂ (fun t => g' t m) z := complex_analytic_lem_13 hB' _
  set r := fun t => g' t m / g t m with h_step_7004
  have hra : AnalyticAt ℂ r z := h_step_49739.div aux_sym_7610 hm
  have aux_sym_398 : ∀ᶠ t in 𝓝 z, g t m ≠ 0 := aux_sym_7610.continuousAt.eventually_ne hm
  have h_step_31969 : g' =ᶠ[𝓝 z] fun t => r t • g t := by
    filter_upwards [aux_sym_398, h_step_26873] with t ht hs
    obtain ⟨M, hM⟩ := matrix_det_eq_of_submodule_lem_2 hs
    have aux_sym_6395 : M.det = r t := by
      have h0 := hM ((Fintype.equivFin _).symm m)
      rw [h_step_7004]
      dsimp only
      rw [eq_div_iff ht]
      exact h0.symm
    funext β
    simp only [Pi.smul_apply, smul_eq_mul, h_step_39327, h_step_31442, aux_decl_650]
    rw [hM, aux_sym_6395]
  have hd : deriv g' z = r z • deriv g z + deriv r z • g z := by
    rw [h_step_31969.deriv_eq]
    exact deriv_fun_smul hra.differentiableAt hga.differentiableAt
  have hz : g' z = r z • g z := h_step_31969.eq_of_nhds
  have h_step_28515 : r z ≠ 0 := by
    intro h0
    apply h_step_13859
    rw [hz, h0, zero_smul]
  show aux_decl_566 (g z) (deriv g z) = aux_decl_566 (g' z) (deriv g' z)
  rw [hd, hz]
  exact ((((hG _ 0).2 (g z) h_step_5611).2 (deriv g z)).2.2.2 (r z) (deriv r z) h_step_28515).symm

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2117.MeasureMatrixNs17
