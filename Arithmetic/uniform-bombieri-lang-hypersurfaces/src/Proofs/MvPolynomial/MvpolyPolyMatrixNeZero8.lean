import Proofs.General.AuxLemmas649

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459.AuxNs376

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

private lemma complex_analytic_of_mvpoly_lem_5 {m N : ℕ} {x : AuxStruct22 m} {χ : AuxStruct22 m → AuxStruct22 N} (hχ : AnalyticAt ℂ χ x)
    (q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun ξ => MvPolynomial.eval (χ ξ) q) x :=
  (AnalyticOnNhd.eval_mvPolynomial q (χ x) (mem_univ _)).comp hχ

private lemma complex_analytic_lem_60 {N n m : ℕ} (C : Pair N n) {x : AuxStruct22 m} {χ : AuxStruct22 m → AuxStruct22 N}
    {b : AuxStruct22 m → Fin n → AuxStruct22 C.R} (hχ : AnalyticAt ℂ χ x) (hb : ∀ j r, AnalyticAt ℂ (fun ξ => b ξ j r) x)
    (a : Fin (n + 1)) (i : Fin C.P) : AnalyticAt ℂ (fun ξ => C.aux_sym_77 (χ ξ) (b ξ) a i) x := by
  cases a using Fin.cases with
  | zero => simpa only [Pair.aux_sym_77, Fin.cons_zero] using complex_analytic_of_mvpoly_lem_5 hχ (C.euler i)
  | succ j =>
    simp only [Pair.aux_sym_77, Fin.cons_succ, aux_decl_119]
    exact Finset.analyticAt_fun_sum _ fun r _ => (hb j r).mul (complex_analytic_of_mvpoly_lem_5 hχ _)

private lemma complex_analytic_lem_100 {n M k P : ℕ} {x : AuxStruct22 n} (l : Fin M → (Fin k → Fin P) → ℂ)
    {y : AuxStruct22 n → AuxStruct22 M} {B : AuxStruct22 n → Fin k → AuxStruct22 P} (hy : ∀ i, AnalyticAt ℂ (fun ξ => y ξ i) x)
    (hB : ∀ a i, AnalyticAt ℂ (fun ξ => B ξ a i) x) : AnalyticAt ℂ (fun ξ => aux_sym_71 l (y ξ) (B ξ)) x := by
  simp only [aux_sym_71, aux_sym_14, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ =>
    analyticAt_const.mul ((hy i).mul (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hB _ _)))

theorem aux_lem_18054 : auxDef_11256 := by
  intro h_step_50921 h_step_28269 _ h_step_14264 h_step_11989 h_step_14892 h_step_47409 h_step_10487 M n C Z u δ hn hδ hD h_step_16022
  obtain ⟨K, hK⟩ := h_step_11989 (M + 1) n C
  let C' : aux_sym_1527 (M + 1) n := ⟨C, K, hK⟩
  let y : AuxStruct22 n × ℂ → AuxStruct22 (M + 1) := Z.aux_sym_177 u.num 1
  let c : AuxStruct22 n × ℂ → Fin n → AuxStruct22 C.R := fun p j => Z.aux_sym_177 (u.lift j) 1 p
  let P : AuxStruct22 n × ℂ → ℂ := fun p => aux_sym_71 u.coeff (y p) (C.aux_sym_77 (y p) (c p))
  let w : AuxStruct22 n × ℂ → ℝ := fun p =>
    C.aux_sym_1459 δ (C'.auxDef_780 δ) (y p) (c p) - (1 + δ) * Real.log (‖P p‖ ^ 2)
  obtain ⟨a, ha⟩ := (h_step_14892 (M + 1) n C' δ hn).1
  obtain ⟨B, hB⟩ := u.compare
  have h_step_31412 : ∀ x, C'.auxDef_780 δ x ≤ max a 0 := by
    intro x
    show sInf _ ≤ _
    by_cases hb : BddBelow {a | ∃ ψ, C'.auxDef_8313 δ ψ ∧ ψ x = a}
    · exact (csInf_le hb ⟨fun _ => a, ha, rfl⟩).trans (le_max_left _ _)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have h_step_26073 : ∀ p ∈ Z.aux_sym_8060, 0 < aux_sym_1914 (y p) ∧ 0 < aux_decl_156 (C.aux_sym_77 (y p) (c p)) ∧ 0 < B ∧ 0 < ‖P p‖ ^ 2 := by
    intro p hp
    have hb := u.basis p hp
    have hY : 0 < aux_sym_1914 (y p) := aux_lt_lem_989 hb.1.1.1
    have hG : 0 < aux_decl_156 (C.aux_sym_77 (y p) (c p)) := (((h_step_28269 C.P (n + 1)).1 _).2.1).2 hb.2.2
    have hX : 0 < 1 + aux_sym_1914 p.1 := by
      have : 0 ≤ aux_sym_1914 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : aux_sym_1914 (y p) * aux_decl_156 (C.aux_sym_77 (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + aux_sym_1914 p.1)) := (hB p hp _ rfl).1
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
  refine ⟨w, (1 + δ) * Real.log B + max a 0, ?_, ?_⟩
  · intro U t hUt
    obtain ⟨hU, htd, htp⟩ := hUt
    have aux_sym_7163 : AnalyticOnNhd ℂ t U := ((h_step_50921 n U hU).1 t htd).1
    let χ : AuxStruct22 n → AuxStruct22 (M + 1) := fun ξ => y (ξ, t ξ)
    let b : AuxStruct22 n → Fin n → AuxStruct22 C.R := fun ξ => c (ξ, t ξ)
    have hχ : AnalyticOnNhd ℂ χ U := AnalyticOnNhd.pi fun i => complex_of_mvpoly_poly_lem_6 Z htp aux_sym_7163 u.num 1 i
    have hbj : ∀ j r, AnalyticOnNhd ℂ (fun ξ => b ξ j r) U := fun j r =>
      complex_of_mvpoly_poly_lem_6 Z htp aux_sym_7163 (u.lift j) 1 r
    have hb : AnalyticOnNhd ℂ b U := AnalyticOnNhd.pi fun j => AnalyticOnNhd.pi fun r => hbj j r
    have h_step_31635 : ∀ ξ ∈ U, ∀ j, fderiv ℂ χ ξ (aux_decl_1015 j) = aux_decl_119 C.field (χ ξ) (b ξ j) :=
      u.aux_sym_3864 U t ⟨hU, htd, htp⟩
    have hg : AnalyticOnNhd ℂ (fun ξ => P (ξ, t ξ)) U := fun ξ hξ =>
      complex_analytic_lem_100 u.coeff (fun i => complex_of_mvpoly_poly_lem_6 Z htp aux_sym_7163 u.num 1 i ξ hξ)
        (complex_analytic_lem_60 C (hχ ξ hξ) fun j r => hbj j r ξ hξ)
    refine h_step_10487 (M + 1) n C' δ U χ b (fun ξ => P (ξ, t ξ)) (fun ξ => w (ξ, t ξ)) hn hU hχ hb hg ?_
    intro s hs
    have hbs := u.basis _ (htp s hs)
    have hframe : complexDerivDef_41 χ s = Fin.cons (χ s) fun j => aux_decl_119 C.field (χ s) (b s j) := by
      simp only [complexDerivDef_41, h_step_31635 s hs]
    refine ⟨?_, hbs.2, fun j => (h_step_31635 s hs j).symm, ?_, rfl, ?_⟩
    · rw [hframe]
      exact ((h_step_14264 (M + 1) n C (χ s) hbs.1.1).2.1 (b s) hbs.2).2.1 hbs.1
    · intro h0
      change P (s, t s) = 0 at h0
      have h2 := (h_step_26073 _ (htp s hs)).2.2.2
      rw [h0, norm_zero] at h2
      norm_num at h2
    · obtain ⟨D, h_step_42601⟩ := hD (s, t s) (htp s hs)
      obtain ⟨v, aux_sym_6589⟩ := ((h_step_14264 (M + 1) n C (χ s) hbs.1.1).2.2.1 hbs.1).2
      have hUs : U ∈ 𝓝 s := hU.mem_nhds hs
      have hχs : Tendsto χ (𝓝 s) (𝓝[C.aux_sym_8060] (χ s)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hχ s hs).continuousAt.tendsto,
          Filter.mem_of_superset hUs fun r hr => (u.basis _ (htp r hr)).1.1⟩
      have aux_sym_398 : ∀ᶠ r in 𝓝 s, r ∈ U ∧ C.derivDef (χ r) D ∧ C.AuxNs3938 (χ r) v :=
        Filter.Eventually.and hUs (((hχ s hs).continuousAt.tendsto.eventually h_step_42601).and (hχs.eventually aux_sym_6589))
      obtain ⟨O, h_step_27215, hOo, h_step_16278⟩ := _root_.eventually_nhds_iff.1 aux_sym_398
      refine ⟨D + v, ?_⟩
      filter_upwards [hOo.mem_nhds h_step_16278] with r hr φ hφ
      obtain ⟨δ', h_step_10571, aux_sym_5513⟩ := (((h_step_14892 (M + 1) n C' δ hn).2.1 φ hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi δ ∈ 𝓝[>] δ)).exists
      obtain ⟨h, aux_sym_8602, hh⟩ := h_step_16022 δ' aux_sym_5513
      have h_step_48755 : ∀ r' ∈ O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}, -(D + v) ≤ φ (χ r') := by
        rintro r' ⟨h_step_4837, h_step_18219⟩
        obtain ⟨h_step_30454, h_step_21353, h_step_714⟩ := h_step_27215 r' h_step_4837
        have := h_step_47409 (M + 1) n C' δ' φ (χ r') D v (by linarith) h_step_10571
          (u.basis _ (htp r' h_step_30454)).1 h_step_21353 (hh _ (htp r' h_step_30454) h_step_18219) h_step_714
        linarith
      have aux_sym_446 : r ∈ closure (O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}) :=
        (eval_ne_zero_of_mvpoly_complex_lem_6 aux_sym_8602).open_subset_closure_inter hOo hr
      have hcont : ContinuousWithinAt (fun ξ => φ (χ ξ)) O r :=
        (hφ.1.1.continuousOn.comp (hχ.continuousOn.mono fun ξ hξ => (h_step_27215 ξ hξ).1)
          fun ξ hξ => (u.basis _ (htp ξ (h_step_27215 ξ hξ).1)).1.1.1) r hr
      have := mem_closure_iff_nhdsWithin_neBot.1 aux_sym_446
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
        (eventually_nhdsWithin_of_forall h_step_48755)
  · intro p hp
    obtain ⟨hY, hG, h_step_35682, hP⟩ := h_step_26073 p hp
    have hX : 0 < 1 + aux_sym_1914 p.1 := by
      have : 0 ≤ aux_sym_1914 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : aux_sym_1914 (y p) * aux_decl_156 (C.aux_sym_77 (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + aux_sym_1914 p.1)) := (hB p hp _ rfl).1
    have aux_sym_5417 := Real.log_le_log (mul_pos hY hG) hcmp
    rw [Real.log_mul hY.ne' hG.ne', Real.log_mul h_step_35682.ne' (mul_pos hP hX).ne',
      Real.log_mul hP.ne' hX.ne'] at aux_sym_5417
    have key := mul_le_mul_of_nonneg_left aux_sym_5417 (by linarith : (0 : ℝ) ≤ 1 + δ)
    have he := h_step_31412 (y p)
    simp only [w, Pair.aux_sym_1459]
    push_cast
    linarith

end aux_sym_5167.AuxNs5459.AuxNs376
