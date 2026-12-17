import Proofs.General.AuxLemmas649

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376.MeasureMvpolyNs22

open aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

private lemma complex_frequently_ne_lem_3 {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∃ᶠ t in 𝓝[≠] z, t ∈ closedBall (0 : ℂ) 1 := by
  obtain ⟨w, hw, hwz⟩ : ∃ w ∈ closedBall (0 : ℂ) 1, w ≠ z := by
    by_cases h : z = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨0, by simp, Ne.symm h⟩
  let f : ℝ → ℂ := fun s => (1 - s) • z + s • w
  have hf : Continuous f := by fun_prop
  have aux_sym_706 : f 0 = z := by simp [f]
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, f s ∈ closedBall (0 : ℂ) 1 ∧ f s ≠ z := by
    intro s hs
    refine ⟨(convex_closedBall (0 : ℂ) 1) hz hw (by linarith [hs.2]) hs.1.le (by ring), fun h => ?_⟩
    have : s • (w - z) = 0 := by
      have : f s - z = s • (w - z) := by simp only [f]; module
      rw [← this, h, sub_self]
    rcases smul_eq_zero.1 this with h1 | h1
    · exact hs.1.ne' h1
    · exact hwz (sub_eq_zero.1 h1)
  have aux_sym_398 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, aux_sym_398.mono fun s hs => (hmem s hs).2⟩
    rw [← aux_sym_706]
    exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.frequently (aux_sym_398.mono fun s hs => (hmem s hs).1).frequently

private lemma continuous_lem_36 {k : ℕ} : Continuous fun B : Fin k → AuxStruct22 N => aux_decl_156 B := by
  unfold aux_decl_156
  refine continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun x : Fin k → AuxStruct22 N => star (x a) ⬝ᵥ x b
  exact Continuous.dotProduct (by fun_prop) (by fun_prop)

theorem eventually_nhds_of_complex_lem_6 (h_step_28269 : sum_aux_7) (C : Pair N n) {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hc : AnalyticOnNhd ℂ c (closedBall 0 1))
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs146 (X z) (c z)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∀ᶠ t in 𝓝 z, C.AuxNs146 (X t) (c t) := by
  have h_step_17180 : ∀ f : ℂ → ℂ, AnalyticAt ℂ f z → (∀ t ∈ closedBall (0 : ℂ) 1, f t = 0) → ∀ᶠ t in 𝓝 z, f t = 0 :=
    fun f hf h0 => hf.frequently_zero_iff_eventually_zero.1
      ((complex_frequently_ne_lem_3 hz).mono fun t ht => h0 t ht)
  have h_step_33693 : ∀ i, AnalyticAt ℂ (fun t => X t i) z := analyticAt_pi_iff.1 (hX z hz)
  have aux_sym_8159 : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (X t) p) z := fun p => by
    simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial (A := ℂ) h_step_33693 p
  have heq : ∀ j, ∀ᶠ t in 𝓝 z, MvPolynomial.eval (X t) (C.eqn j) = 0 := fun j =>
    h_step_17180 _ (aux_sym_8159 _) fun t ht => (hB t ht).1.2 j
  have aux_sym_8036 : ∀ᶠ t in 𝓝 z, X t ≠ 0 := (hX z hz).continuousAt.eventually_ne (hB z hz).1.1
  have hcc : ∀ j i, ContinuousAt (fun t => c t j i) z := fun j i =>
    (continuous_apply i).continuousAt.comp ((continuous_apply j).continuousAt.comp (hc z hz).continuousAt)
  have hcont : ContinuousAt (fun t => C.aux_sym_77 (X t) (c t)) z := by
    refine continuousAt_pi.2 fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Pair.aux_sym_77, Fin.cons_zero]
      exact continuousAt_pi.2 fun l => (aux_sym_8159 _).continuousAt
    · simp only [Pair.aux_sym_77, Fin.cons_succ]
      refine continuousAt_pi.2 fun l => ?_
      simp only [aux_decl_119]
      exact tendsto_finsetSum _ fun i _ => (hcc j i).mul (aux_sym_8159 _).continuousAt
  have h_step_8739 : ∀ᶠ t in 𝓝 z, 0 < aux_decl_156 (C.aux_sym_77 (X t) (c t)) :=
    continuousAt_const.eventually_lt (continuous_lem_36.continuousAt.comp hcont)
      (((h_step_28269 C.P (n + 1)).1 _).2.1.2 (hB z hz).2)
  filter_upwards [Filter.eventually_all.2 heq, aux_sym_8036, h_step_8739] with t h1 h3 h4
  exact ⟨⟨h3, h1⟩, ((h_step_28269 C.P (n + 1)).1 _).2.1.1 h4⟩

end aux_sym_5167.AuxNs5459.AuxNs376.MeasureMvpolyNs22
