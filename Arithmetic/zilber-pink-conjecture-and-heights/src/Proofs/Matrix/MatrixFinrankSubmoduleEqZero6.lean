import Proofs.Galois.GaloisNumberFieldMatrix2
import Proofs.Matrix.MatrixComplexDerivEq5
import Proofs.Submodule.FinrankSubmoduleLinearMap3

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_4453
open Matrix Complex Filter Topology
open aux_sym_2859 (aux_sym_1065 aux_sym_2758 aux_sym_529 aux_sym_8435 aux_sym_5497 aux_sym_1914)

private theorem aux_eq_zero_lem_362 {ι : Type} : aux_sym_529 (0 : ι → ℤ) = 0 := by
  funext i; simp [aux_sym_529]

private theorem aux_eq_lem_3304 {ι : Type} (a b : ι → ℤ) : aux_sym_529 (a + b) = aux_sym_529 a + aux_sym_529 b := by
  funext i; simp [aux_sym_529]

variable {ι : Type} [Fintype ι]

private theorem eq_zero_of_matrix_complex_lem_28 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : aux_sym_8435 E J f) (q w : ι → ℝ) (h : ∀ t : ℝ, f (t • w + q) = 0) : f (J *ᵥ w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    aux_sym_1065 E q f (aux_sym_2859.aux_sym_13 J t w) * exp ((Real.pi * ‖t‖ ^ 2 * aux_sym_1914 E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.aux_sym_6188 q w
  have h_step_38824 : ∀ t : ℝ, g t = 0 := by
    intro t
    simp [hg, aux_sym_1065, aux_sym_2859.aux_sym_13, h]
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
  simpa [hg, aux_sym_1065, aux_sym_2859.aux_sym_13, aux_sym_2859.aux_sym_2758, Complex.exp_ne_zero] using hI

private theorem eq_zero_of_matrix_complex_lem_24 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : aux_sym_8435 E J f) (q w : ι → ℝ) (h : ∀ n : ℕ, f ((1 / 2 ^ n : ℝ) • w + q) = 0) (t : ℝ) :
    f (t • w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    aux_sym_1065 E q f (aux_sym_2859.aux_sym_13 J t w) * exp ((Real.pi * ‖t‖ ^ 2 * aux_sym_1914 E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.aux_sym_6188 q w
  have aux_sym_2202 : ∀ n : ℕ, g ((1 / 2 ^ n : ℝ) : ℂ) = 0 := by
    intro n
    simp only [hg, aux_sym_1065, aux_sym_2859.aux_sym_13, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
    rw [h n]
    simp
  have h_step_25427 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / 2 ^ n : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (1 / 2 ^ n : ℝ)) atTop (𝓝 0) := by
          have h2 := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
          simpa [one_div, Function.comp_def] using h2
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall aux_sym_2202)
  have aux_sym_9449 : g (t : ℂ) = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) h_step_25427 (Set.mem_univ _)
  simp only [hg, aux_sym_1065, aux_sym_2859.aux_sym_13, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at aux_sym_9449
  simpa [aux_sym_2859.aux_sym_2758, Complex.exp_ne_zero] using aux_sym_9449

variable [DecidableEq ι]

private theorem eq_zero_of_matrix_complex_lem_12 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (L : AddSubgroup (ι → ℤ)) (N : ℕ) (w : ι → ℝ) (hN : 0 < N) (hL : ∀ a : ι → ℤ, N • a ∈ L)
    (hf : aux_sym_8435 E J f) (hz : ∀ n : ℕ, ∀ a ∈ L, f ((1 / 2 ^ n : ℝ) • w + aux_sym_529 a) = 0) :
    ∃ W ∈ aux_sym_5497 J w, ∀ x ∈ W, f x = 0 := by
  let P : Set (Submodule ℝ (ι → ℝ)) := {U | w ∈ U ∧ ∀ u ∈ U, ∀ a ∈ L, f (u + aux_sym_529 a) = 0}
  have h_step_39849 : Submodule.span ℝ {w} ∈ P := by
    refine ⟨Submodule.mem_span_singleton_self _, fun u hu a ha => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact eq_zero_of_matrix_complex_lem_24 hf (aux_sym_529 a) w (fun n => hz n a ha) c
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
      have := eq_zero_of_matrix_complex_lem_28 hf (u + aux_sym_529 a) u' fun t => by
        rw [← add_assoc]
        exact h_step_33826.2 _ (U.add_mem (U.smul_mem t hu') hu) a ha
      rwa [Matrix.mulVecLin_apply, show u + J *ᵥ u' + aux_sym_529 a = J *ᵥ u' + (u + aux_sym_529 a) by abel]
    exact aux_sym_6938 V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := Matrix.mulVecLin J) hx))
  rcases aux_sym_2859.aux_sym_7925 ι U L N hN hL with aux_sym_8683 | ⟨v, hvU, aux_sym_6589⟩
  · refine ⟨U, ⟨aux_sym_8683, aux_sym_5952, h_step_33826.1⟩, fun x hx => ?_⟩
    simpa [aux_eq_zero_lem_362] using h_step_33826.2 x hx 0 L.zero_mem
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
      simp only [aux_eq_lem_3304]
      abel
    let V := U ⊔ Submodule.span ℝ {v}
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left h_step_33826.1, fun x hx a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have := hS _ (aux_sym_1264 _ ⟨u, hu, a, ha, rfl⟩ _ (aux_sym_6589 c))
      rwa [show c • v + (u + aux_sym_529 a) = u + c • v + aux_sym_529 a by abel] at this
    exact hvU (aux_sym_6938 V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))

private def submoduleComplexFinsetDef_4 {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ) (L : AddSubgroup (ι → ℤ))
    (w : ι → ℝ) (n : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {ξ | ∀ j : ℤ, |j| ≤ 2 ^ n → ∀ a ∈ L, ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w + aux_sym_529 a) = 0}
  add_mem' := by
    intro ξ ζ hξ hζ j hj a ha
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hξ j hj a ha, hζ j hj a ha, add_zero]
  zero_mem' := by
    intro j _ a ha
    simp
  smul_mem' := by
    intro c ξ hξ j hj a ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hξ j hj a ha, mul_zero]

private lemma le_of_complex_lem_17 {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
    (L : AddSubgroup (ι → ℤ)) (w : ι → ℝ) (n : ℕ) :
    submoduleComplexFinsetDef_4 r f L w (n + 1) ≤ submoduleComplexFinsetDef_4 r f L w n := by
  intro ξ hξ j hj a ha
  have hj2 : |2 * j| ≤ 2 ^ (n + 1) := by
    rw [abs_mul, pow_succ]
    have : |(2 : ℤ)| = 2 := by norm_num
    rw [this]
    linarith
  have h := hξ (2 * j) hj2 a ha
  have aux_sym_2202 : ((2 * j : ℤ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [aux_sym_2202] at h
  exact h

theorem aux_lem_5858 : aux_sym_2832.aux_sym_7288.aux_sym_2948 := by
  intro ι _ _ E J r f L N w W hN hL hf hW hξ
  set V := submoduleComplexFinsetDef_4 r f L w
  have hanti : Antitone V := antitone_nat_of_succ_le (le_of_complex_lem_17 r f L w)
  have aux_sym_8036 : ∀ n, V n ≠ ⊥ := by
    intro n h
    obtain ⟨ξ, h_step_12211, h_step_15142⟩ := hξ n
    have hmem : ξ ∈ V n := h_step_15142
    rw [h, Submodule.mem_bot] at hmem
    exact h_step_12211 hmem
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, Module.finrank ℂ (V n₀) ≤ Module.finrank ℂ (V n) := by
    obtain ⟨n₀, h⟩ := Nat.sInf_mem (Set.range_nonempty fun n => Module.finrank ℂ (V n))
    refine ⟨n₀, fun n => ?_⟩
    have h' : Module.finrank ℂ (V n₀) = _ := h
    rw [h']
    exact Nat.sInf_le ⟨n, rfl⟩
  have aux_sym_3246 : ∀ n, V n₀ ≤ V n := by
    intro n
    have hmax : V (max n n₀) = V n₀ :=
      Submodule.eq_of_le_of_finrank_le (hanti (le_max_right n n₀)) (hn₀ _)
    exact hmax ▸ hanti (le_max_left n n₀)
  obtain ⟨ξ, h_step_15498, h_step_12211⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (aux_sym_8036 n₀)
  have hF : aux_sym_8435 E J fun p => ∑ i, ξ i * f i p := (aux_sym_2859.aux_lem_1878 ι E J).2.2 r ξ f hf
  have hz : ∀ n : ℕ, ∀ a ∈ L, (fun p => ∑ i, ξ i * f i p) ((1 / 2 ^ n : ℝ) • w + aux_sym_529 a) = 0 := by
    intro n a ha
    have h1 : |(1 : ℤ)| ≤ 2 ^ n := by
      rw [abs_one]; exact one_le_pow₀ (by norm_num)
    have := aux_sym_3246 n h_step_15498 1 h1 a ha
    simpa using this
  obtain ⟨W', hW', aux_sym_6647⟩ := eq_zero_of_matrix_complex_lem_12 L N w hN hL hF hz
  exact ⟨ξ, h_step_12211, fun x hx => aux_sym_6647 x (hW.2 hW' hx)⟩

end aux_sym_2832.aux_sym_4453
