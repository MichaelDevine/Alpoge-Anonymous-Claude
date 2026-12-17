import Proofs.General.AuxLemmas407

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459

private lemma eval_ne_zero_of_mvpoly_complex_lem_6 {n : ℕ} {h : MvPolynomial (Fin n) ℂ} (hh : h ≠ 0) :
    Dense {ξ : AuxStruct22 n | MvPolynomial.eval ξ h ≠ 0} := by
  rw [dense_iff_inter_open]
  intro O hO ⟨z, hz⟩
  by_contra hempty
  have aux_sym_6647 : (fun ξ : AuxStruct22 n => MvPolynomial.eval ξ h) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hO.mem_nhds hz] with ξ hξ
    by_contra aux_sym_8036
    exact hempty ⟨ξ, hξ, aux_sym_8036⟩
  have aux_sym_3246 := (AnalyticOnNhd.eval_mvPolynomial h).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) aux_sym_6647
  exact hh (MvPolynomial.funext fun ξ => by simpa using aux_sym_3246 (mem_univ ξ))

private lemma aux_lt_lem_989 {k : ℕ} {y : AuxStruct22 k} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩

private lemma complex_of_mvpoly_poly_lem_9 {n : ℕ} {U : Set (AuxStruct22 n)} {t : AuxStruct22 n → ℂ} (ht : AnalyticOnNhd ℂ t U)
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) : AnalyticOnNhd ℂ (fun ξ => aux_sym_636 S (ξ, t ξ)) U := by
  intro ξ hξ
  simp only [aux_sym_636, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    ((AnalyticOnNhd.eval_mvPolynomial _) ξ (mem_univ ξ)).mul ((ht ξ hξ).pow k)

private lemma complex_of_mvpoly_poly_lem_6 {n : ℕ} (Z : aux_sym_280 n) {U : Set (AuxStruct22 n)} {t : AuxStruct22 n → ℂ}
    (aux_sym_5944 : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.aux_sym_8060) (ht : AnalyticOnNhd ℂ t U) {ι : Type}
    (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (i : ι) :
    AnalyticOnNhd ℂ (fun ξ => Z.aux_sym_177 S e (ξ, t ξ) i) U := fun ξ hξ =>
  (complex_of_mvpoly_poly_lem_9 ht (S i) ξ hξ).div
    (((AnalyticOnNhd.eval_mvPolynomial Z.aux_sym_8326) ξ (mem_univ ξ)).pow e) (pow_ne_zero _ (aux_sym_5944 ξ hξ).2)

private lemma complex_analytic_lem_100 {n M k : ℕ} {x : AuxStruct22 n} (l : Fin M → (Fin k → Fin M) → ℂ)
    {y : AuxStruct22 n → AuxStruct22 M} {B : AuxStruct22 n → Fin k → AuxStruct22 M} (hy : ∀ i, AnalyticAt ℂ (fun ξ => y ξ i) x)
    (hB : ∀ a i, AnalyticAt ℂ (fun ξ => B ξ a i) x) : AnalyticAt ℂ (fun ξ => aux_sym_71 l (y ξ) (B ξ)) x := by
  simp only [aux_sym_71, aux_sym_14, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ =>
    analyticAt_const.mul ((hy i).mul (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hB _ _)))

theorem aux_lem_18054 : auxDef_11256 := by
  intro h_step_50921 h_step_28269 _ h_step_11989 h_step_14892 h_step_47409 h_step_10487 M n C Z u δ hn hδ hD h_step_16022
  obtain ⟨K, hK⟩ := h_step_11989 (M + 1) n C
  let C' : aux_sym_1527 (M + 1) n := ⟨C, K, hK⟩
  let frame : AuxStruct22 n × ℂ → Fin (n + 1) → AuxStruct22 (M + 1) := fun p a => Z.aux_sym_177 (u.num a) u.e p
  let P : AuxStruct22 n × ℂ → ℂ := fun p => aux_sym_71 u.coeff (u.aux_sym_296 p) (frame p)
  let w : AuxStruct22 n × ℂ → ℝ := fun p =>
    aux_sym_1459 δ (C'.auxDef_780 δ) (u.aux_sym_296 p) (frame p) - (1 + δ) * Real.log (‖P p‖ ^ 2)
  obtain ⟨c, hc⟩ := (h_step_14892 (M + 1) n C' δ hn).1
  obtain ⟨B, hB⟩ := u.compare
  have h_step_31412 : ∀ y, C'.auxDef_780 δ y ≤ max c 0 := by
    intro y
    show sInf _ ≤ _
    by_cases hb : BddBelow {a | ∃ ψ, C'.auxDef_8313 δ ψ ∧ ψ y = a}
    · exact (csInf_le hb ⟨fun _ => c, hc, rfl⟩).trans (le_max_left _ _)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have h_step_26073 : ∀ p ∈ Z.aux_sym_8060, 0 < aux_sym_1914 (u.aux_sym_296 p) ∧ 0 < aux_decl_156 (frame p) ∧ 0 < B ∧ 0 < ‖P p‖ ^ 2 := by
    intro p hp
    have hfr := u.frame p hp
    have hY : 0 < aux_sym_1914 (u.aux_sym_296 p) := aux_lt_lem_989 hfr.1.1
    have hG : 0 < aux_decl_156 (frame p) := (((h_step_28269 (M + 1) (n + 1)).1 (frame p)).2.1).2 hfr.2.2
    have hX : 0 < 1 + aux_sym_1914 p.1 := by
      have : 0 ≤ aux_sym_1914 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : aux_sym_1914 (u.aux_sym_296 p) * aux_decl_156 (frame p) ≤ B * (‖P p‖ ^ 2 * (1 + aux_sym_1914 p.1)) := (hB p hp).1
    have aux_sym_8200 := lt_of_lt_of_le (mul_pos hY hG) hcmp
    have hQ : 0 ≤ ‖P p‖ ^ 2 * (1 + aux_sym_1914 p.1) := by positivity
    have h_step_35682 : 0 < B := by
      by_contra h_step_6099
      rw [not_lt] at h_step_6099
      nlinarith [mul_le_mul_of_nonneg_right h_step_6099 hQ]
    refine ⟨hY, hG, h_step_35682, ?_⟩
    by_contra hP
    have h0 : ‖P p‖ ^ 2 = 0 := le_antisymm (not_lt.1 hP) (by positivity)
    rw [h0, zero_mul, mul_zero] at aux_sym_8200
    exact lt_irrefl _ aux_sym_8200
  refine ⟨w, (1 + δ) * Real.log B + max c 0, ?_, ?_⟩
  · intro U t hUt
    obtain ⟨hU, htd, htp⟩ := hUt
    have aux_sym_7163 : AnalyticOnNhd ℂ t U := ((h_step_50921 n U hU).1 t htd).1
    have hfi : ∀ a i, AnalyticOnNhd ℂ (fun ξ => Z.aux_sym_177 (u.num a) u.e (ξ, t ξ) i) U :=
      fun a i => complex_of_mvpoly_poly_lem_6 Z htp aux_sym_7163 (u.num a) u.e i
    let χ : AuxStruct22 n → AuxStruct22 (M + 1) := fun ξ => u.aux_sym_296 (ξ, t ξ)
    have hχ : AnalyticOnNhd ℂ χ U := AnalyticOnNhd.pi fun i => hfi 0 i
    have h_step_31635 : ∀ ξ ∈ U, complexDerivDef_41 χ ξ = frame (ξ, t ξ) := u.aux_sym_3864 U t ⟨hU, htd, htp⟩
    have hg : AnalyticOnNhd ℂ (fun ξ => P (ξ, t ξ)) U := fun ξ hξ =>
      complex_analytic_lem_100 u.coeff (fun i => hfi 0 i ξ hξ) (fun a i => hfi a i ξ hξ)
    refine h_step_10487 (M + 1) n C' δ U χ (fun ξ => P (ξ, t ξ)) (fun ξ => w (ξ, t ξ)) hn hU hχ hg ?_
    intro s hs
    refine ⟨by rw [h_step_31635 s hs]; exact u.frame _ (htp s hs), ?_, by simp only [w]; rw [h_step_31635 s hs], ?_⟩
    · intro h0
      have := (h_step_26073 _ (htp s hs)).2.2.2
      simp only [h0, norm_zero] at this
      norm_num at this
    · obtain ⟨D, h_step_42601⟩ := hD (s, t s) (htp s hs)
      obtain ⟨W, h_step_15989, h_step_51250, h_step_12165⟩ := _root_.eventually_nhds_iff.1 h_step_42601
      refine ⟨D, ?_⟩
      have hSo : IsOpen (U ∩ χ ⁻¹' W) := hχ.continuousOn.isOpen_inter_preimage hU h_step_51250
      filter_upwards [hSo.mem_nhds ⟨hs, h_step_12165⟩] with r hr φ hφ
      obtain ⟨δ', h_step_10571, aux_sym_5513⟩ := (((h_step_14892 (M + 1) n C' δ hn).2.1 φ hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi δ ∈ 𝓝[>] δ)).exists
      obtain ⟨h, aux_sym_8602, hh⟩ := h_step_16022 δ' aux_sym_5513
      have h_step_48755 : ∀ r' ∈ (U ∩ χ ⁻¹' W) ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}, -D ≤ φ (χ r') := by
        rintro r' ⟨⟨h_step_30454, h_step_38377⟩, h_step_18219⟩
        exact h_step_47409 (M + 1) n C' δ' φ (χ r') D (by linarith) h_step_10571
          (u.frame _ (htp r' h_step_30454)).1 (h_step_15989 _ h_step_38377) (hh _ (htp r' h_step_30454) h_step_18219)
      have aux_sym_446 : r ∈ closure ((U ∩ χ ⁻¹' W) ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}) :=
        (eval_ne_zero_of_mvpoly_complex_lem_6 aux_sym_8602).open_subset_closure_inter hSo hr
      have hcont : ContinuousWithinAt (fun ξ => φ (χ ξ)) (U ∩ χ ⁻¹' W) r :=
        (hφ.1.1.continuousOn.comp (hχ.continuousOn.mono inter_subset_left)
          fun ξ hξ => (u.frame _ (htp ξ hξ.1)).1.1) r hr
      have := mem_closure_iff_nhdsWithin_neBot.1 aux_sym_446
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
        (eventually_nhdsWithin_of_forall h_step_48755)
  · intro p hp
    obtain ⟨hY, hG, h_step_35682, hP⟩ := h_step_26073 p hp
    have hX : 0 < 1 + aux_sym_1914 p.1 := by
      have : 0 ≤ aux_sym_1914 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : aux_sym_1914 (u.aux_sym_296 p) * aux_decl_156 (frame p) ≤ B * (‖P p‖ ^ 2 * (1 + aux_sym_1914 p.1)) := (hB p hp).1
    have aux_sym_5417 := Real.log_le_log (mul_pos hY hG) hcmp
    rw [Real.log_mul hY.ne' hG.ne', Real.log_mul h_step_35682.ne' (mul_pos hP hX).ne',
      Real.log_mul hP.ne' hX.ne'] at aux_sym_5417
    have key := mul_le_mul_of_nonneg_left aux_sym_5417 (by linarith : (0 : ℝ) ≤ 1 + δ)
    have he := h_step_31412 (u.aux_sym_296 p)
    simp only [w, aux_sym_1459]
    push_cast
    linarith

end aux_sym_5167.AuxNs5459
