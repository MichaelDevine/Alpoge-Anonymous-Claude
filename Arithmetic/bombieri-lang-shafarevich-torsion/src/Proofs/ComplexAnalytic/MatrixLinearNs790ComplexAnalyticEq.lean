import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6
set_option autoImplicit false

namespace MatrixLinearNs790
open Matrix Complex Filter Topology

private theorem complex_analytic_eq_zero_lem_6 {ι : Type} : artinGaloisDef_98 (0 : ι → ℤ) = 0 := by
  funext i; simp [artinGaloisDef_98]

private theorem cont_eq_zero_lem_8 {ι : Type} (a b : ι → ℤ) : artinGaloisDef_98 (a + b) = artinGaloisDef_98 a + artinGaloisDef_98 b := by
  funext i; simp [artinGaloisDef_98]

variable {ι : Type} [Fintype ι]

private theorem complex_analytic_eq_zero_of_cont_lem {g : ℝ → ℂ} (hg : Continuous g)
    (h : ∀ (n : ℕ) (j : ℤ), g ((j : ℝ) / 2 ^ n) = 0) (c : ℝ) : g c = 0 := by
  have ht : Tendsto (fun n : ℕ => ((⌊c * 2 ^ n⌋ : ℤ) : ℝ) / 2 ^ n) atTop (𝓝 c) := by
    have h0 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h0.const_sub c)
      tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · have hp : (0 : ℝ) < 2 ^ n := by positivity
      rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
      linarith [Int.sub_one_lt_floor (c * 2 ^ n)]
    · have hp : (0 : ℝ) < 2 ^ n := by positivity
      rw [div_le_iff₀ hp]
      exact Int.floor_le _
  exact tendsto_nhds_unique ((hg.tendsto c).comp ht)
    (tendsto_const_nhds.congr fun n => (h n _).symm)

private theorem complex_analytic_eq_zero_of_matrix_lem_4 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : ComplexAnalyticNs154 E J f) (q w : ι → ℝ) (h : ∀ t : ℝ, f (t • w + q) = 0) : f (J *ᵥ w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    SchemesCurvesNs116 E q f (core_arithmetic_le_lem J t w) * exp ((Real.pi * ‖t‖ ^ 2 * matrixNormSumDef E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.artinGaloisDef_934 q w
  have h_eq_hyp_6764 : ∀ t : ℝ, g t = 0 := by
    intro t
    simp [hg, SchemesCurvesNs116, core_arithmetic_le_lem, h]
  have h_frequently_hyp : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall fun n => h_eq_hyp_6764 _)
  have hI : g I = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) h_frequently_hyp (Set.mem_univ I)
  simpa [hg, SchemesCurvesNs116, core_arithmetic_le_lem, complexAnalyticDef_42, Complex.exp_ne_zero] using hI

theorem submodule_eq_lem_282 : MatrixLinearNs224 → PolynomialRingsNs1828 := by
  intro val_fld_5760 ι _ _ E J f L N ω hN hL hf hz
  let P : Set (Submodule ℝ (ι → ℝ)) := {U | artinGaloisDef_98 ω ∈ U ∧ ∀ u ∈ U, ∀ a ∈ L, f (u + artinGaloisDef_98 a) = 0}
  have h_step_hyp_45128 : Submodule.span ℝ {artinGaloisDef_98 ω} ∈ P := by
    refine ⟨Submodule.mem_span_singleton_self _, fun u hu a ha => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact complex_analytic_eq_zero_of_cont_lem (g := fun c : ℝ => f (c • artinGaloisDef_98 ω + artinGaloisDef_98 a))
      (by have := hf.cont; fun_prop)
      (fun n j => hz n j a ha) c
  obtain ⟨U, h_le_hyp_9500, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance P ⟨_, h_step_hyp_45128⟩
  have submodule_mem_lem_284 : ∀ V ∈ P, U ≤ V → V ≤ U := fun V hV hUV => by
    by_contra hVU
    exact hmax V hV (lt_of_le_of_ne hUV fun e => hVU (e ▸ le_rfl))
  have matrix_eq_zero_lem_168 : ∀ x ∈ U, J *ᵥ x ∈ U := by
    intro x hx
    let V := U ⊔ U.map (Matrix.mulVecLin J)
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left h_le_hyp_9500.1, fun v core_arithmetic_eq_lem_15176 a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 core_arithmetic_eq_lem_15176
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.1 hy
      have := complex_analytic_eq_zero_of_matrix_lem_4 hf (u + artinGaloisDef_98 a) u' fun t => by
        rw [← add_assoc]
        exact h_le_hyp_9500.2 _ (U.add_mem (U.smul_mem t hu') hu) a ha
      rwa [Matrix.mulVecLin_apply, show u + J *ᵥ u' + artinGaloisDef_98 a = J *ᵥ u' + (u + artinGaloisDef_98 a) by abel]
    exact submodule_mem_lem_284 V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := Matrix.mulVecLin J) hx))
  rcases val_fld_5760 ι U L N hN hL with log_height_finrank_le_lem_62 | ⟨w, h_mem_hyp_2694, hw⟩
  · refine ⟨U, ⟨log_height_finrank_le_lem_62, matrix_eq_zero_lem_168, h_le_hyp_9500.1⟩, fun x hx => ?_⟩
    simpa [complex_analytic_eq_zero_lem_6] using h_le_hyp_9500.2 x hx 0 L.zero_mem
  · exfalso
    let S : Set (ι → ℝ) := {x | ∃ u ∈ U, ∃ a ∈ L, x = u + artinGaloisDef_98 a}
    have hS : ∀ x ∈ closure S, f x = 0 := by
      have hsub : S ⊆ f ⁻¹' {0} := by
        rintro _ ⟨u, hu, a, ha, rfl⟩
        exact h_le_hyp_9500.2 u hu a ha
      exact fun x hx => closure_minimal hsub (isClosed_singleton.preimage hf.cont) hx
    have matrix_linear_le_lem_250 : ∀ y ∈ S, ∀ x ∈ closure S, x + y ∈ closure S := by
      rintro _ ⟨u, hu, a, ha, rfl⟩ x hx
      refine map_mem_closure (f := fun x => x + (u + artinGaloisDef_98 a)) (by fun_prop) hx ?_
      rintro _ ⟨u', hu', a', ha', rfl⟩
      refine ⟨u' + u, U.add_mem hu' hu, a' + a, L.add_mem ha' ha, ?_⟩
      simp only [cont_eq_zero_lem_8]
      abel
    let V := U ⊔ Submodule.span ℝ {w}
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left h_le_hyp_9500.1, fun v core_arithmetic_eq_lem_15176 a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 core_arithmetic_eq_lem_15176
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have := hS _ (matrix_linear_le_lem_250 _ ⟨u, hu, a, ha, rfl⟩ _ (hw c))
      rwa [show c • w + (u + artinGaloisDef_98 a) = u + c • w + artinGaloisDef_98 a by abel] at this
    exact h_mem_hyp_2694 (submodule_mem_lem_284 V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)))

end MatrixLinearNs790
