import Proofs.General.AuxLemmas649

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376.MeasureMvpolyNs12

open aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

private lemma eq_of_complex_lem_988 {f g h : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (hh : ContDiffAt ℝ 2 h z) (a b : ℝ) (v : ℂ) :
    aux_sym_3547 (fun t => a * f t - b * g t + h t) z v = a * aux_sym_3547 f z v - b * aux_sym_3547 g z v + aux_sym_3547 h z v := by
  have hd : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ h t := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp), hh.eventually (by simp)] with t h1 h2 h3
    exact ⟨h1.differentiableAt (by norm_num), h2.differentiableAt (by norm_num),
      h3.differentiableAt (by norm_num)⟩
  have heq : fderiv ℝ (fun t => a * f t - b * g t + h t) =ᶠ[𝓝 z]
      fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t := by
    filter_upwards [hd] with t ⟨h1, h2, h3⟩
    exact (((h1.hasFDerivAt.const_mul a).sub (h2.hasFDerivAt.const_mul b)).add h3.hasFDerivAt).fderiv
  have hF : ∀ {k : ℂ → ℝ}, ContDiffAt ℝ 2 k z → DifferentiableAt ℝ (fderiv ℝ k) z := fun hk =>
    (hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold aux_sym_3547
  have h2 : fderiv ℝ (fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t) z =
      a • fderiv ℝ (fderiv ℝ f) z - b • fderiv ℝ (fderiv ℝ g) z + fderiv ℝ (fderiv ℝ h) z :=
    ((((hF hf).hasFDerivAt.const_smul a).sub ((hF hg).hasFDerivAt.const_smul b)).add (hF hh).hasFDerivAt).fderiv
  rw [heq.fderiv_eq, h2]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

private lemma of_complex_lem_790 {k : ℕ} {B : ℂ → Fin k → AuxStruct22 N} {z : ℂ} (hB : ContDiffAt ℝ 2 B z) :
    ContDiffAt ℝ 2 (fun t => aux_decl_156 (B t)) z := by
  have hc : ∀ a i, ContDiffAt ℝ 2 (fun t => B t a i) z := fun a i =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hB a) i
  have hs : ∀ a i, ContDiffAt ℝ 2 (fun t => star (B t a i)) z := fun a i =>
    (Complex.conjCLE.contDiff.contDiffAt).comp z (hc a i)
  have hm : ∀ a b, ContDiffAt ℝ 2 (fun t => star (B t a) ⬝ᵥ B t b) z := fun a b => by
    simp only [dotProduct, Pi.star_apply]
    exact ContDiffAt.sum fun i _ => (hs a i).mul (hc b i)
  unfold aux_decl_156
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  refine (Complex.reCLM.contDiff.contDiffAt).comp z (ContDiffAt.sum fun σ _ => ?_)
  exact contDiffAt_const.mul (contDiffAt_prod fun i _ => hm _ _)

private lemma aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private lemma log_lem_14 {y : AuxStruct22 N} (hy : y ≠ 0) : ContDiffAt ℝ 2 (fun w => Real.log (aux_sym_1914 w)) y := by
  have h : ContDiffAt ℝ 2 (fun w : AuxStruct22 N => aux_sym_1914 w) y := by
    unfold aux_sym_1914
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 contDiffAt_id i).norm_sq (𝕜 := ℂ)
  exact h.log (aux_lt_lem_788 hy).ne'

private lemma complex_analytic_lem_60 (C : Pair N n) {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R} {z : ℂ}
    (hX : AnalyticAt ℂ X z) (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun t => C.aux_sym_77 (X t) (c t)) z := by
  have h_step_33693 : ∀ i, AnalyticAt ℂ (fun t => X t i) z := analyticAt_pi_iff.1 hX
  have aux_sym_8159 : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (X t) p) z := fun p => by
    simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial (A := ℂ) h_step_33693 p
  have hci : ∀ j i, AnalyticAt ℂ (fun t => c t j i) z := fun j =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j)
  refine analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun l => ?_
  induction a using Fin.cases with
  | zero => simpa [Pair.aux_sym_77] using aux_sym_8159 (C.euler l)
  | succ j =>
    simp only [Pair.aux_sym_77, Fin.cons_succ, aux_decl_119]
    convert Finset.analyticAt_sum Finset.univ fun i _ => (hci j i).mul (aux_sym_8159 (C.value i l)) using 1
    ext t
    simp [Finset.sum_apply]

theorem deriv_eq_of_complex_analytic_lem_5 (hL : matrixComplexAnalyticDef_2) (h_step_28269 : sum_aux_7) (C : aux_sym_1527 N n) (δ : ℝ) {φ : AuxStruct22 N → ℝ}
    (hφ : auxDef_262 φ) (X : ℂ → AuxStruct22 N) (c : ℂ → Fin n → AuxStruct22 C.R) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hc : AnalyticAt ℂ c z) (hB : ∀ᶠ t in 𝓝 z, C.AuxNs146 (X t) (c t)) :
    ContDiffAt ℝ 2 (fun t => C.aux_sym_1459 δ φ (X t) (c t)) z ∧
      aux_sym_3547 (fun t => C.aux_sym_1459 δ φ (X t) (c t)) z 1 = C.aux_sym_198 δ φ (X z) (deriv X z) := by
  have hB0 := hB.self_of_nhds
  have h_step_48588 : X z ≠ 0 := hB0.1.1
  have hXR : ContDiffAt ℝ 2 X z := (hX.contDiffAt (n := 2)).restrict_scalars ℝ
  have h_step_41774 : ContDiffAt ℝ 2 (fun t => C.aux_sym_77 (X t) (c t)) z :=
    ((complex_analytic_lem_60 C.toPair hX hc).contDiffAt (n := 2)).restrict_scalars ℝ
  have h_step_8739 : 0 < aux_decl_156 (C.aux_sym_77 (X z) (c z)) := ((h_step_28269 C.P (n + 1)).1 _).2.1.2 hB0.2
  have h1 : ContDiffAt ℝ 2 (fun t => Real.log (aux_decl_156 (C.aux_sym_77 (X t) (c t)))) z :=
    (of_complex_lem_790 h_step_41774).log h_step_8739.ne'
  have aux_sym_5417 : ContDiffAt ℝ 2 (fun w => Real.log (aux_sym_1914 w)) (X z) := log_lem_14 h_step_48588
  have h2 : ContDiffAt ℝ 2 (fun t => Real.log (aux_sym_1914 (X t))) z := aux_sym_5417.comp z hXR
  have hφ2 : ContDiffAt ℝ 2 φ (X z) :=
    (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds h_step_48588)).of_le (by simp)
  have h3 : ContDiffAt ℝ 2 (fun t => φ (X t)) z := hφ2.comp z hXR
  have h_step_47910 : (fun t => C.aux_sym_1459 δ φ (X t) (c t)) = fun t =>
      (1 + δ) * Real.log (aux_decl_156 (C.aux_sym_77 (X t) (c t))) -
        (((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ) * Real.log (aux_sym_1914 (X t)) + φ (X t) := rfl
  refine ⟨?_, ?_⟩
  · rw [h_step_47910]
    exact ((contDiffAt_const.mul h1).sub (contDiffAt_const.mul h2)).add h3
  · rw [h_step_47910, eq_of_complex_lem_988 h1 h2 h3]
    have e1 := C.aux_sym_2840.2.2 X c z hX hc hB
    have e2 : aux_sym_3547 (fun t => Real.log (aux_sym_1914 (X t))) z 1 = aux_decl_566 (X z) (deriv X z) := by
      rw [show (fun t => Real.log (aux_sym_1914 (X t))) = (fun w => Real.log (aux_sym_1914 w)) ∘ X from rfl,
        hL.2.1 ℂ (AuxStruct22 N) _ X z 1 aux_sym_5417 hX]
      exact (((h_step_28269 N 0).2 (X z) h_step_48588).2 _).1
    have aux_sym_7858 : aux_sym_3547 (fun t => φ (X t)) z 1 = aux_sym_3547 φ (X z) (deriv X z) := by
      rw [show (fun t => φ (X t)) = φ ∘ X from rfl, hL.2.1 ℂ (AuxStruct22 N) _ X z 1 hφ2 hX]
      rfl
    rw [e1, e2, aux_sym_7858]
    rfl

end aux_sym_5167.AuxNs5459.AuxNs376.MeasureMvpolyNs12
