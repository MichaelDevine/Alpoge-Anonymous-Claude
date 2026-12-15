import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic

private lemma abs_exists_of_mvpoly_poly_lem_12 {n : ℕ} {h : MvPolynomial (Fin n) ℂ} (hh : h ≠ 0) :
    Dense {ξ : Space2 n | MvPolynomial.eval ξ h ≠ 0} := by
  rw [dense_iff_inter_open]
  intro O hO ⟨z, hz⟩
  by_contra hempty
  have witt_subspace_eq_zero_lem_174 : (fun ξ : Space2 n => MvPolynomial.eval ξ h) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hO.mem_nhds hz] with ξ hξ
    by_contra coeff_ne_zero_of_val_lem
    exact hempty ⟨ξ, hξ, coeff_ne_zero_of_val_lem⟩
  have core_arithmetic_eq_lem_7230 := (AnalyticOnNhd.eval_mvPolynomial h).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) witt_subspace_eq_zero_lem_174
  exact hh (MvPolynomial.funext fun ξ => by simpa using core_arithmetic_eq_lem_7230 (mem_univ ξ))

private lemma polynomial_rings_lt_lem_202 {k : ℕ} {y : Space2 k} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩

private lemma analytic_eq_of_mvpoly_poly_lem_10 {n : ℕ} {U : Set (Space2 n)} {t : Space2 n → ℂ} (ht : AnalyticOnNhd ℂ t U)
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) : AnalyticOnNhd ℂ (fun ξ => abelianHeightsDef_36 S (ξ, t ξ)) U := by
  intro ξ hξ
  simp only [abelianHeightsDef_36, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    ((AnalyticOnNhd.eval_mvPolynomial _) ξ (mem_univ ξ)).mul ((ht ξ hξ).pow k)

private lemma analytic_eq_of_mvpoly_poly_lem_6 {n : ℕ} (Z : CombinatoricsGraphNs30 n) {U : Set (Space2 n)} {t : Space2 n → ℂ}
    (IsConvexMeasureExistsPred82 : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.matrix_linear_nonempty_lem_12) (ht : AnalyticOnNhd ℂ t U) {ι : Type}
    (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (i : ι) :
    AnalyticOnNhd ℂ (fun ξ => Z.artin_galois_eq_lem_56 S e (ξ, t ξ) i) U := fun ξ hξ =>
  (analytic_eq_of_mvpoly_poly_lem_10 ht (S i) ξ hξ).div
    (((AnalyticOnNhd.eval_mvPolynomial Z.matrix_linear_eq_lem_10600) ξ (mem_univ ξ)).pow e) (pow_ne_zero _ (IsConvexMeasureExistsPred82 ξ hξ).2)

private lemma complex_analytic_eq_lem_674 {n M k : ℕ} {x : Space2 n} (l : Fin M → (Fin k → Fin M) → ℂ)
    {y : Space2 n → Space2 M} {B : Space2 n → Fin k → Space2 M} (hy : ∀ i, AnalyticAt ℂ (fun ξ => y ξ i) x)
    (hB : ∀ a i, AnalyticAt ℂ (fun ξ => B ξ a i) x) : AnalyticAt ℂ (fun ξ => derivDef_2 l (y ξ) (B ξ)) x := by
  simp only [derivDef_2, mvpolyPolyMvpolyDef, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ =>
    analyticAt_const.mul ((hy i).mul (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hB _ _)))

theorem complex_analytic_eq_lem_550 : IsCoreArithmeticEqPred2390 := by
  intro h_step_hyp_57534 h_eq_hyp_4872 _ h_step_hyp_13586 h_step_hyp_16904 h_step_hyp_53560 h_step_hyp_11906 M n C Z u δ hn hδ hD h_le_hyp_4390
  obtain ⟨K, hK⟩ := h_step_hyp_13586 (M + 1) n C
  let C' : MatrixLinearClassesNs (M + 1) n := ⟨C, K, hK⟩
  let frame : Space2 n × ℂ → Fin (n + 1) → Space2 (M + 1) := fun p a => Z.artin_galois_eq_lem_56 (u.num a) u.e p
  let P : Space2 n × ℂ → ℂ := fun p => derivDef_2 u.coeff (u.core_arithmetic_nonempty_lem p) (frame p)
  let w : Space2 n × ℂ → ℝ := fun p =>
    logDef_16 δ (C'.IsAbsExistsPred38 δ) (u.core_arithmetic_nonempty_lem p) (frame p) - (1 + δ) * Real.log (‖P p‖ ^ 2)
  obtain ⟨c, hc⟩ := (h_step_hyp_16904 (M + 1) n C' δ hn).1
  obtain ⟨B, hB⟩ := u.compare
  have h_le_hyp_8786 : ∀ y, C'.IsAbsExistsPred38 δ y ≤ max c 0 := by
    intro y
    show sInf _ ≤ _
    by_cases hb : BddBelow {a | ∃ ψ, C'.IsMatrixLinearMemPred60 δ ψ ∧ ψ y = a}
    · exact (csInf_le hb ⟨fun _ => c, hc, rfl⟩).trans (le_max_left _ _)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have h_step_hyp_29500 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, 0 < matrixNormSumDef (u.core_arithmetic_nonempty_lem p) ∧ 0 < matrixMatrixDef_4 (frame p) ∧ 0 < B ∧ 0 < ‖P p‖ ^ 2 := by
    intro p hp
    have hfr := u.frame p hp
    have hY : 0 < matrixNormSumDef (u.core_arithmetic_nonempty_lem p) := polynomial_rings_lt_lem_202 hfr.1.1
    have hG : 0 < matrixMatrixDef_4 (frame p) := (((h_eq_hyp_4872 (M + 1) (n + 1)).1 (frame p)).2.1).2 hfr.2.2
    have hX : 0 < 1 + matrixNormSumDef p.1 := by
      have : 0 ≤ matrixNormSumDef p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : matrixNormSumDef (u.core_arithmetic_nonempty_lem p) * matrixMatrixDef_4 (frame p) ≤ B * (‖P p‖ ^ 2 * (1 + matrixNormSumDef p.1)) := (hB p hp).1
    have mvpoly_poly_tot_deg_le_lem_206 := lt_of_lt_of_le (mul_pos hY hG) hcmp
    have hQ : 0 ≤ ‖P p‖ ^ 2 * (1 + matrixNormSumDef p.1) := by positivity
    have h_lt_hyp_1470 : 0 < B := by
      by_contra h_le_hyp_1628
      rw [not_lt] at h_le_hyp_1628
      nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_1628 hQ]
    refine ⟨hY, hG, h_lt_hyp_1470, ?_⟩
    by_contra hP
    have h0 : ‖P p‖ ^ 2 = 0 := le_antisymm (not_lt.1 hP) (by positivity)
    rw [h0, zero_mul, mul_zero] at mvpoly_poly_tot_deg_le_lem_206
    exact lt_irrefl _ mvpoly_poly_tot_deg_le_lem_206
  refine ⟨w, (1 + δ) * Real.log B + max c 0, ?_, ?_⟩
  · intro U t hUt
    obtain ⟨hU, htd, htp⟩ := hUt
    have core_arithmetic_prop_lem_2528 : AnalyticOnNhd ℂ t U := ((h_step_hyp_57534 n U hU).1 t htd).1
    have hfi : ∀ a i, AnalyticOnNhd ℂ (fun ξ => Z.artin_galois_eq_lem_56 (u.num a) u.e (ξ, t ξ) i) U :=
      fun a i => analytic_eq_of_mvpoly_poly_lem_6 Z htp core_arithmetic_prop_lem_2528 (u.num a) u.e i
    let χ : Space2 n → Space2 (M + 1) := fun ξ => u.core_arithmetic_nonempty_lem (ξ, t ξ)
    have hχ : AnalyticOnNhd ℂ χ U := AnalyticOnNhd.pi fun i => hfi 0 i
    have h_eq_hyp_5496 : ∀ ξ ∈ U, derivDef_128 χ ξ = frame (ξ, t ξ) := u.mvpoly_poly_ideal_eq_zero_lem_10 U t ⟨hU, htd, htp⟩
    have hg : AnalyticOnNhd ℂ (fun ξ => P (ξ, t ξ)) U := fun ξ hξ =>
      complex_analytic_eq_lem_674 u.coeff (fun i => hfi 0 i ξ hξ) (fun a i => hfi a i ξ hξ)
    refine h_step_hyp_11906 (M + 1) n C' δ U χ (fun ξ => P (ξ, t ξ)) (fun ξ => w (ξ, t ξ)) hn hU hχ hg ?_
    intro s hs
    refine ⟨by rw [h_eq_hyp_5496 s hs]; exact u.frame _ (htp s hs), ?_, by simp only [w]; rw [h_eq_hyp_5496 s hs], ?_⟩
    · intro h0
      have := (h_step_hyp_29500 _ (htp s hs)).2.2.2
      simp only [h0, norm_zero] at this
      norm_num at this
    · obtain ⟨D, h_step_hyp_48150⟩ := hD (s, t s) (htp s hs)
      obtain ⟨W, h_le_hyp_4372, h_eq_hyp_8942, h_step_hyp_13802⟩ := _root_.eventually_nhds_iff.1 h_step_hyp_48150
      refine ⟨D, ?_⟩
      have hSo : IsOpen (U ∩ χ ⁻¹' W) := hχ.continuousOn.isOpen_inter_preimage hU h_eq_hyp_8942
      filter_upwards [hSo.mem_nhds ⟨hs, h_step_hyp_13802⟩] with r hr φ hφ
      obtain ⟨δ', h_step_hyp_12002, prop_fld_1140⟩ := (((h_step_hyp_16904 (M + 1) n C' δ hn).2.1 φ hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi δ ∈ 𝓝[>] δ)).exists
      obtain ⟨h, infPlaceFinPlaceDiscrDef, hh⟩ := h_le_hyp_4390 δ' prop_fld_1140
      have h_step_hyp_55074 : ∀ r' ∈ (U ∩ χ ⁻¹' W) ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}, -D ≤ φ (χ r') := by
        rintro r' ⟨⟨h_step_hyp_34538, h_step_hyp_43452⟩, h_step_hyp_20600⟩
        exact h_step_hyp_53560 (M + 1) n C' δ' φ (χ r') D (by linarith) h_step_hyp_12002
          (u.frame _ (htp r' h_step_hyp_34538)).1 (h_le_hyp_4372 _ h_step_hyp_43452) (hh _ (htp r' h_step_hyp_34538) h_step_hyp_20600)
      have polynomial_rings_eq_lem_148 : r ∈ closure ((U ∩ χ ⁻¹' W) ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}) :=
        (abs_exists_of_mvpoly_poly_lem_12 infPlaceFinPlaceDiscrDef).open_subset_closure_inter hSo hr
      have hcont : ContinuousWithinAt (fun ξ => φ (χ ξ)) (U ∩ χ ⁻¹' W) r :=
        (hφ.1.1.continuousOn.comp (hχ.continuousOn.mono inter_subset_left)
          fun ξ hξ => (u.frame _ (htp ξ hξ.1)).1.1) r hr
      have := mem_closure_iff_nhdsWithin_neBot.1 polynomial_rings_eq_lem_148
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
        (eventually_nhdsWithin_of_forall h_step_hyp_55074)
  · intro p hp
    obtain ⟨hY, hG, h_lt_hyp_1470, hP⟩ := h_step_hyp_29500 p hp
    have hX : 0 < 1 + matrixNormSumDef p.1 := by
      have : 0 ≤ matrixNormSumDef p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : matrixNormSumDef (u.core_arithmetic_nonempty_lem p) * matrixMatrixDef_4 (frame p) ≤ B * (‖P p‖ ^ 2 * (1 + matrixNormSumDef p.1)) := (hB p hp).1
    have diff_on_diff_exists_lem_8 := Real.log_le_log (mul_pos hY hG) hcmp
    rw [Real.log_mul hY.ne' hG.ne', Real.log_mul h_lt_hyp_1470.ne' (mul_pos hP hX).ne',
      Real.log_mul hP.ne' hX.ne'] at diff_on_diff_exists_lem_8
    have key := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by linarith : (0 : ℝ) ≤ 1 + δ)
    have he := h_le_hyp_8786 (u.core_arithmetic_nonempty_lem p)
    simp only [w, logDef_16]
    push_cast
    linarith

end Arithmetic2.Hyperbolic
