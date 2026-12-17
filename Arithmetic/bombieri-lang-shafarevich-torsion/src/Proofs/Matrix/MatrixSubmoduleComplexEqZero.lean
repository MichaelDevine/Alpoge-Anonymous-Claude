import Mathlib
import Proofs.Galois.GaloisIntermediateFieldMatrix
set_option autoImplicit false

namespace aux_sym_2859
open Matrix Complex Filter Topology

private theorem aux_eq_zero_lem_145 {ι : Type} : aux_sym_529 (0 : ι → ℤ) = 0 := by
  funext i; simp [aux_sym_529]

private theorem aux_eq_lem_15308 {ι : Type} (a b : ι → ℤ) : aux_sym_529 (a + b) = aux_sym_529 a + aux_sym_529 b := by
  funext i; simp [aux_sym_529]

variable {ι : Type} [Fintype ι]

private theorem eq_zero_of_complex_continuous_lem_2 {g : ℝ → ℂ} (hg : Continuous g)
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

private theorem eq_zero_of_matrix_complex_lem_25 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : aux_sym_8435 E J f) (q w : ι → ℝ) (h : ∀ t : ℝ, f (t • w + q) = 0) : f (J *ᵥ w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    aux_sym_1065 E q f (aux_sym_13 J t w) * exp ((Real.pi * ‖t‖ ^ 2 * aux_sym_1914 E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.aux_sym_6188 q w
  have h_step_38824 : ∀ t : ℝ, g t = 0 := by
    intro t
    simp [hg, aux_sym_1065, aux_sym_13, h]
  have h_step_25427 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall fun n => h_step_38824 _)
  have hI : g I = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) h_step_25427 (Set.mem_univ I)
  simpa [hg, aux_sym_1065, aux_sym_13, aux_sym_2758, Complex.exp_ne_zero] using hI

theorem aux_lem_20589 : aux_sym_705 → aux_sym_8648 := by
  intro aux_sym_9466 ι _ _ E J f L N ω hN hL hf hz
  let P : Set (Submodule ℝ (ι → ℝ)) := {U | aux_sym_529 ω ∈ U ∧ ∀ u ∈ U, ∀ a ∈ L, f (u + aux_sym_529 a) = 0}
  have h_step_39849 : Submodule.span ℝ {aux_sym_529 ω} ∈ P := by
    refine ⟨Submodule.mem_span_singleton_self _, fun u hu a ha => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact eq_zero_of_complex_continuous_lem_2 (g := fun c : ℝ => f (c • aux_sym_529 ω + aux_sym_529 a))
      (by have := hf.cont; fun_prop)
      (fun n j => hz n j a ha) c
  obtain ⟨U, h_step_33826, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance P ⟨_, h_step_39849⟩
  have aux_sym_6938 : ∀ V ∈ P, U ≤ V → V ≤ U := fun V hV hUV => by
    by_contra hVU
    exact hmax V hV (lt_of_le_of_ne hUV fun e => hVU (e ▸ le_rfl))
  have aux_sym_5952 : ∀ x ∈ U, J *ᵥ x ∈ U := by
    intro x hx
    let V := U ⊔ U.map (Matrix.mulVecLin J)
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left h_step_33826.1, fun v aux_sym_6589 a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 aux_sym_6589
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.1 hy
      have := eq_zero_of_matrix_complex_lem_25 hf (u + aux_sym_529 a) u' fun t => by
        rw [← add_assoc]
        exact h_step_33826.2 _ (U.add_mem (U.smul_mem t hu') hu) a ha
      rwa [Matrix.mulVecLin_apply, show u + J *ᵥ u' + aux_sym_529 a = J *ᵥ u' + (u + aux_sym_529 a) by abel]
    exact aux_sym_6938 V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := Matrix.mulVecLin J) hx))
  rcases aux_sym_9466 ι U L N hN hL with aux_sym_8683 | ⟨w, h_step_34755, hw⟩
  · refine ⟨U, ⟨aux_sym_8683, aux_sym_5952, h_step_33826.1⟩, fun x hx => ?_⟩
    simpa [aux_eq_zero_lem_145] using h_step_33826.2 x hx 0 L.zero_mem
  · exfalso
    let S : Set (ι → ℝ) := {x | ∃ u ∈ U, ∃ a ∈ L, x = u + aux_sym_529 a}
    have hS : ∀ x ∈ closure S, f x = 0 := by
      have hsub : S ⊆ f ⁻¹' {0} := by
        rintro _ ⟨u, hu, a, ha, rfl⟩
        exact h_step_33826.2 u hu a ha
      exact fun x hx => closure_minimal hsub (isClosed_singleton.preimage hf.cont) hx
    have aux_sym_1264 : ∀ y ∈ S, ∀ x ∈ closure S, x + y ∈ closure S := by
      rintro _ ⟨u, hu, a, ha, rfl⟩ x hx
      refine map_mem_closure (f := fun x => x + (u + aux_sym_529 a)) (by fun_prop) hx ?_
      rintro _ ⟨u', hu', a', ha', rfl⟩
      refine ⟨u' + u, U.add_mem hu' hu, a' + a, L.add_mem ha' ha, ?_⟩
      simp only [aux_eq_lem_15308]
      abel
    let V := U ⊔ Submodule.span ℝ {w}
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left h_step_33826.1, fun v aux_sym_6589 a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 aux_sym_6589
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have := hS _ (aux_sym_1264 _ ⟨u, hu, a, ha, rfl⟩ _ (hw c))
      rwa [show c • w + (u + aux_sym_529 a) = u + c • w + aux_sym_529 a by abel] at this
    exact h_step_34755 (aux_sym_6938 V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)))

end aux_sym_2859
