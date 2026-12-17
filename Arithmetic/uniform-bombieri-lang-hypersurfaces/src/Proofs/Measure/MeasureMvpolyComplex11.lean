import Proofs.Measure.MeasureMvpolyComplex8
import Proofs.Measure.MeasureComplexDeriv8

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1479
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem complex_deriv_lem_179 (sh : mvpolyComplexDerivDef_4) (hC : C.mvpolyEvalDef_9) (h : C.mvpolyComplexContinuousDef β e σ r) {f : X → ℂ}
    (hf : C.aux_sym_8435 f) (i : Fin k) : DifferentiableOn ℂ (f ∘ σ i) (complexNormDef_42 (e i) r) := by
  intro s₀ hs₀
  obtain ⟨-, -, hσ, hmem⟩ := h.2.2.1 i
  have hD := (AuxNs329.aux_lem_8349 (e i) r).mem_nhds hs₀
  obtain ⟨ρ, hρ, τ, hτ, h_step_2274⟩ := dist_eq_lem_52 sh hC (hmem s₀ hs₀).1
  have aux_sym_398 := (sh 1 X C hC).2.2.2.1 _ τ hτ _ (mem_ball_self hρ)
  rw [h_step_2274] at aux_sym_398
  have ht : Tendsto (σ i) (𝓝 s₀) (𝓝[C.Ω] (σ i s₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hσ.continuousAt hD, mem_of_superset hD fun s hs => (hmem s hs).1⟩
  have heq : f ∘ σ i =ᶠ[𝓝 s₀] (f ∘ τ) ∘ fun s (_ : Fin 1) => complexOptionDef_17 (β i) (e i) s := by
    filter_upwards [ht.eventually aux_sym_398, hD] with s hs h_step_33768
    simp only [Function.comp_apply]
    rw [← AuxNs329.eq_of_complex_lem_60 h i h_step_33768, hs]
  have h_step_3369 : DifferentiableAt ℂ (f ∘ τ) fun _ => complexOptionDef_17 (β i) (e i) s₀ := by
    rw [← AuxNs329.eq_of_complex_lem_60 h i hs₀]
    exact (hf _ τ hτ).differentiableAt (ball_mem_nhds _ hρ)
  have hp : DifferentiableAt ℂ (fun s (_ : Fin 1) => complexOptionDef_17 (β i) (e i) s) s₀ :=
    differentiableAt_pi.2 fun _ => AuxNs329.complex_deriv_of_option_lem_3 _ _ hs₀.1
  exact ((h_step_3369.comp s₀ hp).congr_of_eventuallyEq heq).differentiableWithinAt

theorem complex_eventually_le_of_option_lem (b : Option ℂ) (e : ℕ) :
    ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ (2 * e) * (1 + ‖complexOptionDef_17 b e s‖ ^ 2) ≤ c := by
  have h₁ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (closedBall_mem_nhds 0 one_pos) fun s hs => by simpa using hs)
  cases b with
  | none =>
    refine ⟨2, ?_⟩
    filter_upwards [h₁, self_mem_nhdsWithin] with s hs hs₀
    have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs₀
    have hp : ‖s‖ ^ (2 * e) ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
    have : ‖s‖ ^ (2 * e) * ‖complexOptionDef_17 none e s‖ ^ 2 = 1 := by
      simp only [complexOptionDef_17, Option.elim, norm_inv, norm_pow]
      rw [mul_comm 2 e, pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ hn), one_pow]
    linarith
  | some b =>
    refine ⟨1 * (1 + (‖b‖ + 1) ^ 2), ?_⟩
    filter_upwards [h₁] with s hs
    have : ‖complexOptionDef_17 (some b) e s‖ ≤ ‖b‖ + 1 := by
      refine (norm_add_le b (s ^ e)).trans ?_
      rw [norm_pow]
      gcongr
      exact pow_le_one₀ (norm_nonneg _) hs
    gcongr
    exact pow_le_one₀ (norm_nonneg _) hs

theorem of_complex_lem_18 (sh : mvpolyComplexDerivDef_4) (hC : C.mvpolyEvalDef_9) (h : C.mvpolyComplexContinuousDef β e σ r) {f : X → ℂ}
    (hf : C.AuxNs3221 f) (i : Fin k) : MeromorphicAt (f ∘ σ i) 0 := by
  obtain ⟨he, -, -, hmem⟩ := h.2.2.1 i
  have hD := AuxNs329.complex_nhds_ne_lem he h.1
  obtain ⟨a, K, hK, hb⟩ := (mvpoly_eventually_le_lem_2 hf).exists
  obtain ⟨c, hc⟩ := complex_eventually_le_of_option_lem (β i) (e i)
  set D : ℂ → ℂ := fun s => MvPolynomial.eval (fun _ => complexOptionDef_17 (β i) (e i) s) C.Δ with h_step_7547
  have h_step_48837 : MeromorphicAt D 0 := AuxNs329.mvpoly_eval_of_complex_lem_6 _ _ _
  have hg : MeromorphicAt (fun s => D s ^ a * f (σ i s)) 0 := by
    refine of_complex_deriv_lem_13 (N := 2 * e i * (a * (C.Δ.totalDegree + 1)))
      (c := K * c ^ (a * (C.Δ.totalDegree + 1))) ?_ ?_
    · filter_upwards [hD] with s hs
      refine DifferentiableAt.mul (DifferentiableAt.pow ?_ a)
        ((complex_deriv_lem_179 sh hC h hf.1 i).differentiableAt ((AuxNs329.aux_lem_8349 _ _).mem_nhds hs))
      exact ((complex_deriv_of_mvpoly_lem_6 C.Δ) _).comp s
        (differentiableAt_pi.2 fun _ => AuxNs329.complex_deriv_of_option_lem_3 _ _ hs.1)
    · filter_upwards [hD, hc] with s hs hcs
      have hx := hb _ (hmem s hs).1
      rw [AuxNs329.norm_eq_lem_50, AuxNs329.eq_of_complex_lem_60 h i hs] at hx
      calc _ ≤ ‖s‖ ^ (2 * e i * (a * (C.Δ.totalDegree + 1))) *
            (K * (1 + ‖complexOptionDef_17 (β i) (e i) s‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) := by
            rw [norm_mul, norm_pow]; gcongr
        _ = K * (‖s‖ ^ (2 * e i) * (1 + ‖complexOptionDef_17 (β i) (e i) s‖ ^ 2)) ^ (a * (C.Δ.totalDegree + 1)) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ _ := by gcongr
  refine (hg.div (h_step_48837.pow a)).congr ?_
  filter_upwards [hD] with s hs
  have aux_sym_8036 : D s ≠ 0 := by
    have := hC.2.1 _ (hmem s hs).1
    rwa [AuxNs329.eq_of_complex_lem_60 h i hs] at this
  simp only [Pi.div_apply, Pi.pow_apply, Function.comp_apply]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ aux_sym_8036)

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1479
