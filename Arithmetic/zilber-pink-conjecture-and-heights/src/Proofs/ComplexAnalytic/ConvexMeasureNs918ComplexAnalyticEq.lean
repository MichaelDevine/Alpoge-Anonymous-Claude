import Proofs.MatrixLinear.MatrixLinearNs1842WittSubspaceNs680
import Proofs.CoreArithmetic.MatrixLinearNs790TensorLiouvilleEqPart2
import Proofs.MatrixLinear.MatrixLinearNs790MatrixLinear720

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ConvexMeasureNs918
open Matrix Complex Filter Topology
open MatrixLinearNs790 (SchemesCurvesNs116 complexAnalyticDef_42 artinGaloisDef_98 ComplexAnalyticNs154 ConvexMeasureNs1108 matrixNormSumDef)

private theorem complex_analytic_eq_zero_lem_8 {ι : Type} : artinGaloisDef_98 (0 : ι → ℤ) = 0 := by
  funext i; simp [artinGaloisDef_98]

private theorem matrix_eq_zero_lem_58 {ι : Type} (a b : ι → ℤ) : artinGaloisDef_98 (a + b) = artinGaloisDef_98 a + artinGaloisDef_98 b := by
  funext i; simp [artinGaloisDef_98]

variable {ι : Type} [Fintype ι]

private theorem complex_analytic_eq_zero_of_matrix_lem_6 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : ComplexAnalyticNs154 E J f) (q w : ι → ℝ) (h : ∀ t : ℝ, f (t • w + q) = 0) : f (J *ᵥ w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    SchemesCurvesNs116 E q f (MatrixLinearNs790.core_arithmetic_le_lem J t w) * exp ((Real.pi * ‖t‖ ^ 2 * matrixNormSumDef E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.artinGaloisDef_934 q w
  have h_eq_hyp_6764 : ∀ t : ℝ, g t = 0 := by
    intro t
    simp [hg, SchemesCurvesNs116, MatrixLinearNs790.core_arithmetic_le_lem, h]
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
  simpa [hg, SchemesCurvesNs116, MatrixLinearNs790.core_arithmetic_le_lem, MatrixLinearNs790.complexAnalyticDef_42, Complex.exp_ne_zero] using hI

private theorem complex_analytic_eq_zero_of_matrix_lem_2 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : ComplexAnalyticNs154 E J f) (q w : ι → ℝ) (h : ∀ n : ℕ, f ((1 / 2 ^ n : ℝ) • w + q) = 0) (t : ℝ) :
    f (t • w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    SchemesCurvesNs116 E q f (MatrixLinearNs790.core_arithmetic_le_lem J t w) * exp ((Real.pi * ‖t‖ ^ 2 * matrixNormSumDef E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.artinGaloisDef_934 q w
  have matrix_linear_exists_lem_288 : ∀ n : ℕ, g ((1 / 2 ^ n : ℝ) : ℂ) = 0 := by
    intro n
    simp only [hg, SchemesCurvesNs116, MatrixLinearNs790.core_arithmetic_le_lem, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
    rw [h n]
    simp
  have h_frequently_hyp : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / 2 ^ n : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (1 / 2 ^ n : ℝ)) atTop (𝓝 0) := by
          have h2 := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
          simpa [one_div, Function.comp_def] using h2
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall matrix_linear_exists_lem_288)
  have matrix_linear_exists_lem_1318 : g (t : ℂ) = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) h_frequently_hyp (Set.mem_univ _)
  simp only [hg, SchemesCurvesNs116, MatrixLinearNs790.core_arithmetic_le_lem, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at matrix_linear_exists_lem_1318
  simpa [MatrixLinearNs790.complexAnalyticDef_42, Complex.exp_ne_zero] using matrix_linear_exists_lem_1318

variable [DecidableEq ι]

private theorem complex_analytic_exists_of_matrix_lem {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (L : AddSubgroup (ι → ℤ)) (N : ℕ) (w : ι → ℝ) (hN : 0 < N) (hL : ∀ a : ι → ℤ, N • a ∈ L)
    (hf : ComplexAnalyticNs154 E J f) (hz : ∀ n : ℕ, ∀ a ∈ L, f ((1 / 2 ^ n : ℝ) • w + artinGaloisDef_98 a) = 0) :
    ∃ W ∈ ConvexMeasureNs1108 J w, ∀ x ∈ W, f x = 0 := by
  let P : Set (Submodule ℝ (ι → ℝ)) := {U | w ∈ U ∧ ∀ u ∈ U, ∀ a ∈ L, f (u + artinGaloisDef_98 a) = 0}
  have h_step_hyp_45128 : Submodule.span ℝ {w} ∈ P := by
    refine ⟨Submodule.mem_span_singleton_self _, fun u hu a ha => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact complex_analytic_eq_zero_of_matrix_lem_2 hf (artinGaloisDef_98 a) w (fun n => hz n a ha) c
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
      have := complex_analytic_eq_zero_of_matrix_lem_6 hf (u + artinGaloisDef_98 a) u' fun t => by
        rw [← add_assoc]
        exact h_le_hyp_9500.2 _ (U.add_mem (U.smul_mem t hu') hu) a ha
      rwa [Matrix.mulVecLin_apply, show u + J *ᵥ u' + artinGaloisDef_98 a = J *ᵥ u' + (u + artinGaloisDef_98 a) by abel]
    exact submodule_mem_lem_284 V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := Matrix.mulVecLin J) hx))
  rcases MatrixLinearNs790.convex_measure_eq_zero_lem_822 ι U L N hN hL with log_height_finrank_le_lem_62 | ⟨v, hvU, core_arithmetic_eq_lem_15176⟩
  · refine ⟨U, ⟨log_height_finrank_le_lem_62, matrix_eq_zero_lem_168, h_le_hyp_9500.1⟩, fun x hx => ?_⟩
    simpa [complex_analytic_eq_zero_lem_8] using h_le_hyp_9500.2 x hx 0 L.zero_mem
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
      simp only [matrix_eq_zero_lem_58]
      abel
    let V := U ⊔ Submodule.span ℝ {v}
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left h_le_hyp_9500.1, fun x hx a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have := hS _ (matrix_linear_le_lem_250 _ ⟨u, hu, a, ha, rfl⟩ _ (core_arithmetic_eq_lem_15176 c))
      rwa [show c • v + (u + artinGaloisDef_98 a) = u + c • v + artinGaloisDef_98 a by abel] at this
    exact hvU (submodule_mem_lem_284 V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))

private def submoduleDef_280 {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ) (L : AddSubgroup (ι → ℤ))
    (w : ι → ℝ) (n : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {ξ | ∀ j : ℤ, |j| ≤ 2 ^ n → ∀ a ∈ L, ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w + artinGaloisDef_98 a) = 0}
  add_mem' := by
    intro ξ ζ hξ hζ j hj a ha
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hξ j hj a ha, hζ j hj a ha, add_zero]
  zero_mem' := by
    intro j _ a ha
    simp
  smul_mem' := by
    intro c ξ hξ j hj a ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hξ j hj a ha, mul_zero]

private lemma complex_analytic_le_lem_10 {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
    (L : AddSubgroup (ι → ℤ)) (w : ι → ℝ) (n : ℕ) :
    submoduleDef_280 r f L w (n + 1) ≤ submoduleDef_280 r f L w n := by
  intro ξ hξ j hj a ha
  have hj2 : |2 * j| ≤ 2 ^ (n + 1) := by
    rw [abs_mul, pow_succ]
    have : |(2 : ℤ)| = 2 := by norm_num
    rw [this]
    linarith
  have h := hξ (2 * j) hj2 a ha
  have matrix_linear_exists_lem_288 : ((2 * j : ℤ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [matrix_linear_exists_lem_288] at h
  exact h

theorem core_arithmetic_eq_lem_4514 : OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs1156 := by
  intro ι _ _ E J r f L N w W hN hL hf hW hξ
  set V := submoduleDef_280 r f L w
  have hanti : Antitone V := antitone_nat_of_succ_le (complex_analytic_le_lem_10 r f L w)
  have coeff_ne_zero_of_val_lem : ∀ n, V n ≠ ⊥ := by
    intro n h
    obtain ⟨ξ, h_ne_zero_hyp_416, h_step_hyp_17156⟩ := hξ n
    have hmem : ξ ∈ V n := h_step_hyp_17156
    rw [h, Submodule.mem_bot] at hmem
    exact h_ne_zero_hyp_416 hmem
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, Module.finrank ℂ (V n₀) ≤ Module.finrank ℂ (V n) := by
    obtain ⟨n₀, h⟩ := Nat.sInf_mem (Set.range_nonempty fun n => Module.finrank ℂ (V n))
    refine ⟨n₀, fun n => ?_⟩
    have h' : Module.finrank ℂ (V n₀) = _ := h
    rw [h']
    exact Nat.sInf_le ⟨n, rfl⟩
  have core_arithmetic_eq_lem_7230 : ∀ n, V n₀ ≤ V n := by
    intro n
    have hmax : V (max n n₀) = V n₀ :=
      Submodule.eq_of_le_of_finrank_le (hanti (le_max_right n n₀)) (hn₀ _)
    exact hmax ▸ hanti (le_max_left n n₀)
  obtain ⟨ξ, h_mem_hyp_1266, h_ne_zero_hyp_416⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (coeff_ne_zero_of_val_lem n₀)
  have hF : ComplexAnalyticNs154 E J fun p => ∑ i, ξ i * f i p := (MatrixLinearNs790.matrix_linear_le_lem_136 ι E J).2.2 r ξ f hf
  have hz : ∀ n : ℕ, ∀ a ∈ L, (fun p => ∑ i, ξ i * f i p) ((1 / 2 ^ n : ℝ) • w + artinGaloisDef_98 a) = 0 := by
    intro n a ha
    have h1 : |(1 : ℤ)| ≤ 2 ^ n := by
      rw [abs_one]; exact one_le_pow₀ (by norm_num)
    have := core_arithmetic_eq_lem_7230 n h_mem_hyp_1266 1 h1 a ha
    simpa using this
  obtain ⟨W', hW', witt_subspace_eq_zero_lem_174⟩ := complex_analytic_exists_of_matrix_lem L N w hN hL hF hz
  exact ⟨ξ, h_ne_zero_hyp_416, fun x hx => witt_subspace_eq_zero_lem_174 x (hW.2 hW' hx)⟩

end OptimalSubvarieties.ConvexMeasureNs918
