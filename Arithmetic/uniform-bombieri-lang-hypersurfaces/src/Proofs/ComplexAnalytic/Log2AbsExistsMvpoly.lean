import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic.Log2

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

private lemma matrix_linear_eq_of_mvpoly_poly_lem_110 {m N : ℕ} {x : Space2 m} {χ : Space2 m → Space2 N} (hχ : AnalyticAt ℂ χ x)
    (q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun ξ => MvPolynomial.eval (χ ξ) q) x :=
  (AnalyticOnNhd.eval_mvPolynomial q (χ x) (mem_univ _)).comp hχ

private lemma matrix_linear_eq_lem_5894 {N n m : ℕ} (C : Pair N n) {x : Space2 m} {χ : Space2 m → Space2 N}
    {b : Space2 m → Fin n → Space2 C.R} (hχ : AnalyticAt ℂ χ x) (hb : ∀ j r, AnalyticAt ℂ (fun ξ => b ξ j r) x)
    (a : Fin (n + 1)) (i : Fin C.P) : AnalyticAt ℂ (fun ξ => C.mvpolyPolyCoeffDef (χ ξ) (b ξ) a i) x := by
  cases a using Fin.cases with
  | zero => simpa only [Pair.mvpolyPolyCoeffDef, Fin.cons_zero] using matrix_linear_eq_of_mvpoly_poly_lem_110 hχ (C.euler i)
  | succ j =>
    simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_succ, schemes_curves_prop_lem_8]
    exact Finset.analyticAt_fun_sum _ fun r _ => (hb j r).mul (matrix_linear_eq_of_mvpoly_poly_lem_110 hχ _)

private lemma complex_analytic_eq_lem_674 {n M k P : ℕ} {x : Space2 n} (l : Fin M → (Fin k → Fin P) → ℂ)
    {y : Space2 n → Space2 M} {B : Space2 n → Fin k → Space2 P} (hy : ∀ i, AnalyticAt ℂ (fun ξ => y ξ i) x)
    (hB : ∀ a i, AnalyticAt ℂ (fun ξ => B ξ a i) x) : AnalyticAt ℂ (fun ξ => derivDef_2 l (y ξ) (B ξ)) x := by
  simp only [derivDef_2, mvpolyPolyMvpolyDef, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ =>
    analyticAt_const.mul ((hy i).mul (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hB _ _)))

theorem complex_analytic_eq_lem_550 : IsCoreArithmeticEqPred2390 := by
  intro h_step_hyp_57534 h_eq_hyp_4872 _ h_step_hyp_16184 h_step_hyp_13586 h_step_hyp_16904 h_step_hyp_53560 h_step_hyp_11906 M n C Z u δ hn hδ hD h_le_hyp_4390
  obtain ⟨K, hK⟩ := h_step_hyp_13586 (M + 1) n C
  let C' : MatrixLinearClassesNs (M + 1) n := ⟨C, K, hK⟩
  let y : Space2 n × ℂ → Space2 (M + 1) := Z.artin_galois_eq_lem_56 u.num 1
  let c : Space2 n × ℂ → Fin n → Space2 C.R := fun p j => Z.artin_galois_eq_lem_56 (u.lift j) 1 p
  let P : Space2 n × ℂ → ℂ := fun p => derivDef_2 u.coeff (y p) (C.mvpolyPolyCoeffDef (y p) (c p))
  let w : Space2 n × ℂ → ℝ := fun p =>
    C.logDef_16 δ (C'.IsAbsExistsPred38 δ) (y p) (c p) - (1 + δ) * Real.log (‖P p‖ ^ 2)
  obtain ⟨a, ha⟩ := (h_step_hyp_16904 (M + 1) n C' δ hn).1
  obtain ⟨B, hB⟩ := u.compare
  have h_le_hyp_8786 : ∀ x, C'.IsAbsExistsPred38 δ x ≤ max a 0 := by
    intro x
    show sInf _ ≤ _
    by_cases hb : BddBelow {a | ∃ ψ, C'.IsMatrixLinearMemPred60 δ ψ ∧ ψ x = a}
    · exact (csInf_le hb ⟨fun _ => a, ha, rfl⟩).trans (le_max_left _ _)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have h_step_hyp_29500 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, 0 < matrixNormSumDef (y p) ∧ 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (y p) (c p)) ∧ 0 < B ∧ 0 < ‖P p‖ ^ 2 := by
    intro p hp
    have hb := u.basis p hp
    have hY : 0 < matrixNormSumDef (y p) := polynomial_rings_lt_lem_202 hb.1.1.1
    have hG : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (y p) (c p)) := (((h_eq_hyp_4872 C.P (n + 1)).1 _).2.1).2 hb.2.2
    have hX : 0 < 1 + matrixNormSumDef p.1 := by
      have : 0 ≤ matrixNormSumDef p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : matrixNormSumDef (y p) * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + matrixNormSumDef p.1)) := (hB p hp _ rfl).1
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
  refine ⟨w, (1 + δ) * Real.log B + max a 0, ?_, ?_⟩
  · intro U t hUt
    obtain ⟨hU, htd, htp⟩ := hUt
    have core_arithmetic_prop_lem_2528 : AnalyticOnNhd ℂ t U := ((h_step_hyp_57534 n U hU).1 t htd).1
    let χ : Space2 n → Space2 (M + 1) := fun ξ => y (ξ, t ξ)
    let b : Space2 n → Fin n → Space2 C.R := fun ξ => c (ξ, t ξ)
    have hχ : AnalyticOnNhd ℂ χ U := AnalyticOnNhd.pi fun i => analytic_eq_of_mvpoly_poly_lem_6 Z htp core_arithmetic_prop_lem_2528 u.num 1 i
    have hbj : ∀ j r, AnalyticOnNhd ℂ (fun ξ => b ξ j r) U := fun j r =>
      analytic_eq_of_mvpoly_poly_lem_6 Z htp core_arithmetic_prop_lem_2528 (u.lift j) 1 r
    have hb : AnalyticOnNhd ℂ b U := AnalyticOnNhd.pi fun j => AnalyticOnNhd.pi fun r => hbj j r
    have h_eq_hyp_5496 : ∀ ξ ∈ U, ∀ j, fderiv ℂ χ ξ (convexMeasureDef_898 j) = schemes_curves_prop_lem_8 C.field (χ ξ) (b ξ j) :=
      u.mvpoly_poly_ideal_eq_zero_lem_10 U t ⟨hU, htd, htp⟩
    have hg : AnalyticOnNhd ℂ (fun ξ => P (ξ, t ξ)) U := fun ξ hξ =>
      complex_analytic_eq_lem_674 u.coeff (fun i => analytic_eq_of_mvpoly_poly_lem_6 Z htp core_arithmetic_prop_lem_2528 u.num 1 i ξ hξ)
        (matrix_linear_eq_lem_5894 C (hχ ξ hξ) fun j r => hbj j r ξ hξ)
    refine h_step_hyp_11906 (M + 1) n C' δ U χ b (fun ξ => P (ξ, t ξ)) (fun ξ => w (ξ, t ξ)) hn hU hχ hb hg ?_
    intro s hs
    have hbs := u.basis _ (htp s hs)
    have hframe : derivDef_128 χ s = Fin.cons (χ s) fun j => schemes_curves_prop_lem_8 C.field (χ s) (b s j) := by
      simp only [derivDef_128, h_eq_hyp_5496 s hs]
    refine ⟨?_, hbs.2, fun j => (h_eq_hyp_5496 s hs j).symm, ?_, rfl, ?_⟩
    · rw [hframe]
      exact ((h_step_hyp_16184 (M + 1) n C (χ s) hbs.1.1).2.1 (b s) hbs.2).2.1 hbs.1
    · intro h0
      change P (s, t s) = 0 at h0
      have h2 := (h_step_hyp_29500 _ (htp s hs)).2.2.2
      rw [h0, norm_zero] at h2
      norm_num at h2
    · obtain ⟨D, h_step_hyp_48150⟩ := hD (s, t s) (htp s hs)
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ((h_step_hyp_16184 (M + 1) n C (χ s) hbs.1.1).2.2.1 hbs.1).2
      have hUs : U ∈ 𝓝 s := hU.mem_nhds hs
      have hχs : Tendsto χ (𝓝 s) (𝓝[C.matrix_linear_nonempty_lem_12] (χ s)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hχ s hs).continuousAt.tendsto,
          Filter.mem_of_superset hUs fun r hr => (u.basis _ (htp r hr)).1.1⟩
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ r in 𝓝 s, r ∈ U ∧ C.IsDerivLePred (χ r) D ∧ C.MatrixLinearNs1594 (χ r) v :=
        Filter.Eventually.and hUs (((hχ s hs).continuousAt.tendsto.eventually h_step_hyp_48150).and (hχs.eventually core_arithmetic_eq_lem_15176))
      obtain ⟨O, h_scheme_hyp_26, hOo, h_eq_hyp_2826⟩ := _root_.eventually_nhds_iff.1 matrix_linear_eq_of_mvpoly_poly_lem_12
      refine ⟨D + v, ?_⟩
      filter_upwards [hOo.mem_nhds h_eq_hyp_2826] with r hr φ hφ
      obtain ⟨δ', h_step_hyp_12002, prop_fld_1140⟩ := (((h_step_hyp_16904 (M + 1) n C' δ hn).2.1 φ hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi δ ∈ 𝓝[>] δ)).exists
      obtain ⟨h, infPlaceFinPlaceDiscrDef, hh⟩ := h_le_hyp_4390 δ' prop_fld_1140
      have h_step_hyp_55074 : ∀ r' ∈ O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}, -(D + v) ≤ φ (χ r') := by
        rintro r' ⟨h_mvpoly_poly_mem_hyp_2, h_step_hyp_20600⟩
        obtain ⟨h_step_hyp_34538, h_le_hyp_5952, h_step_hyp_868⟩ := h_scheme_hyp_26 r' h_mvpoly_poly_mem_hyp_2
        have := h_step_hyp_53560 (M + 1) n C' δ' φ (χ r') D v (by linarith) h_step_hyp_12002
          (u.basis _ (htp r' h_step_hyp_34538)).1 h_le_hyp_5952 (hh _ (htp r' h_step_hyp_34538) h_step_hyp_20600) h_step_hyp_868
        linarith
      have polynomial_rings_eq_lem_148 : r ∈ closure (O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}) :=
        (abs_exists_of_mvpoly_poly_lem_12 infPlaceFinPlaceDiscrDef).open_subset_closure_inter hOo hr
      have hcont : ContinuousWithinAt (fun ξ => φ (χ ξ)) O r :=
        (hφ.1.1.continuousOn.comp (hχ.continuousOn.mono fun ξ hξ => (h_scheme_hyp_26 ξ hξ).1)
          fun ξ hξ => (u.basis _ (htp ξ (h_scheme_hyp_26 ξ hξ).1)).1.1.1) r hr
      have := mem_closure_iff_nhdsWithin_neBot.1 polynomial_rings_eq_lem_148
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
        (eventually_nhdsWithin_of_forall h_step_hyp_55074)
  · intro p hp
    obtain ⟨hY, hG, h_lt_hyp_1470, hP⟩ := h_step_hyp_29500 p hp
    have hX : 0 < 1 + matrixNormSumDef p.1 := by
      have : 0 ≤ matrixNormSumDef p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : matrixNormSumDef (y p) * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + matrixNormSumDef p.1)) := (hB p hp _ rfl).1
    have diff_on_diff_exists_lem_8 := Real.log_le_log (mul_pos hY hG) hcmp
    rw [Real.log_mul hY.ne' hG.ne', Real.log_mul h_lt_hyp_1470.ne' (mul_pos hP hX).ne',
      Real.log_mul hP.ne' hX.ne'] at diff_on_diff_exists_lem_8
    have key := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by linarith : (0 : ℝ) ≤ 1 + δ)
    have he := h_le_hyp_8786 (y p)
    simp only [w, Pair.logDef_16]
    push_cast
    linarith

end Arithmetic2.Hyperbolic.Log2
