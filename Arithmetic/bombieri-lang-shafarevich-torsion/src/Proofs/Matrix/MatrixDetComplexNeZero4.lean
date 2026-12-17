import Proofs.Measure.MeasurableMeasureIntegral32
import Proofs.Matrix.MatrixDetComplex16
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace aux_sym_7646.aux_sym_8701.aux_sym_10036
variable {n : ℕ} {Z X : AuxNs6851 n} {ψ : Z.M → X.M} {Ω F : Z.M → ℂ} {c d : AuxStruct121 n Z.M} {c' d' : AuxStruct121 n X.M} {z : Z.M} {f g : E n → ℂ}

theorem aux_sym_2396 (C : AuxStruct12) (hc : complexDerivDef_28 c) (h : z ∈ c.source) : (aux_sym_211 (toP c (c z))).det ≠ 0 := fun e => by
  have p := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source h)).2.2
  rw [((C.aux_sym_4746 n).1 _ (AuxNs459.aux_lem_14517 C hc h)).1, e] at p
  simp at p

theorem aux_sym_7353 (C : AuxStruct12) (hψ : aux_decl_277 ψ F) (h : Pair ψ c c' z) : (aux_sym_211 (aux_decl_361 ψ z)).det * (aux_sym_211 (toP c (c z))).det =
    (aux_sym_211 (toP c' (c' (ψ z)))).det * (aux_sym_211 (fderiv ℝ (aux_decl_367 ψ c c') (c z))).det := by
  rw [← Matrix.det_mul, ← Matrix.det_mul, ← ((C.aux_sym_4746 n).1 _ (AuxNs459.aux_lem_9258 C hψ z)).2.2.1, ← ((C.aux_sym_4746 n).1 _ (AuxNs459.aux_lem_14517 C h.2.1 h.2.2.2)).2.2.1,
    AuxNs459.aux_sym_110 C hψ h]

def AuxStruct54 (ψ : Z.M → X.M) (Ω : Z.M → ℂ) (c : AuxStruct121 n Z.M) (c' : AuxStruct121 n X.M) (f : E n → ℂ) (x : Z.M) : Prop :=
  Pair ψ c c' x ∧ DifferentiableAt ℂ f (c x) ∧ (aux_sym_211 (toP c' (c' (ψ x)))).det * Ω x = f (c x) * (aux_sym_211 (aux_decl_361 ψ x)).det

theorem aux_lem_361 (C : AuxStruct12) (hψ : Continuous ψ) (h : ∀ᶠ x in 𝓝 z, AuxStruct54 ψ Ω c c' f x) (k : ∀ᶠ x in 𝓝 z, AuxStruct54 ψ Ω d d' g x)
    (fr : ¬ ∀ᶠ x in 𝓝 z, (aux_sym_211 (aux_decl_361 ψ x)).det = 0) :
    (aux_sym_211 (toP c' (c' (ψ z)))).det * (g (d z) / (aux_sym_211 (toP d' (d' (ψ z)))).det) = f (c z) := by
  obtain ⟨p, pf, -⟩ := h.self_of_nhds
  obtain ⟨q, h_step_26317, -⟩ := k.self_of_nhds
  have h2 : complexEventuallyNhdsDef_25 (d' ∘ c'.symm) (c' (ψ z)) := AuxNs459.of_complex_deriv_lem_17 p.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds p.2.2.2, d'.open_source.mem_nhds q.2.2.2] with x h3 h4
    exact (AuxNs459.aux_sym_7737 C p.2.1 q.2.1 h3 h4).1)
  have t1 : ContinuousAt (fun x => (aux_sym_211 (aux_sym_79 c' d' (c' (ψ x)))).det * g (d x)) z :=
    (ContinuousAt.comp (f := fun x => c' (ψ x)) (AuxNs459.aux_sym_1335 C h2).continuousAt ((c'.continuousAt p.2.2.2).comp hψ.continuousAt)).mul
      (h_step_26317.continuousAt.comp (d.continuousAt q.2.2.1))
  have t2 : ContinuousAt (fun x => f (c x)) z := pf.continuousAt.comp (c.continuousAt p.2.2.1)
  have e := tendsto_nhds_unique_of_frequently_eq t1 t2 (((not_eventually.1 fr).and_eventually (h.and k)).mono fun x ⟨a, b, b'⟩ => by
    refine mul_right_cancel₀ a ?_
    rw [← b.2.2, mul_assoc, ← b'.2.2, (AuxNs459.aux_sym_7737 C p.2.1 q.2.1 b.1.2.2.2 b'.1.2.2.2).2]
    ring)
  have := aux_sym_2396 C q.2.1 q.2.2.2
  rw [(AuxNs459.aux_sym_7737 C p.2.1 q.2.1 p.2.2.2 q.2.2.2).2]
  refine Eq.trans ?_ e
  field_simp

theorem aux_lem_537 (a : AnalyticAt ℂ f (c z)) (hz : z ∈ c.source) (h : ¬ ∀ᶠ x in 𝓝 z, f (c x) = 0) :
    ∀ᶠ x in 𝓝 z, x ∈ c.source → ¬ ∀ᶠ x' in 𝓝 x, f (c x') = 0 := by
  obtain ⟨ε, e0, hb⟩ := Metric.eventually_nhds_iff_ball.1 a.eventually_analyticAt
  filter_upwards [(c.continuousAt hz).preimage_mem_nhds (Metric.ball_mem_nhds _ e0)] with x hx xs q
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := Metric.ball (c z) ε) hb (convex_ball _ _).isPreconnected hx
    ((c.eventually_nhds (fun y => f y = 0) xs).2 q)
  exact h ((c.eventually_nhds (fun y => f y = 0) hz).1 (mem_of_superset (Metric.ball_mem_nhds _ e0) this))
end aux_sym_7646.aux_sym_8701.aux_sym_10036

namespace aux_sym_7646.aux_sym_8701
open aux_sym_10036 Classical in
theorem aux_lem_1491 : AuxStruct12 → complexAnalyticNormDef → detComplexDerivDef_3 := fun C aux_sym_5420 n Z X ψ Ω hψ h => by
  choose c c' f p hl hf he using h
  have o : aux_decl_277 ψ fun _ => 0 := ⟨hψ, fun z => ⟨_, _, p z, hl z, Eventually.of_forall fun y => by simp⟩⟩
  have D : ∀ z, ∀ᶠ x in 𝓝 z, AuxStruct54 ψ Ω (c z) (c' z) (f z) x := fun z => by
    filter_upwards [AuxNs459.aux_decl_609 hψ (p z), ((c z).eventually_nhds _ (p z).2.2.1).1 (hf z), ((c z).eventually_nhds _ (p z).2.2.1).1 (he z)] with x a b e
    refine ⟨a, b, mul_right_cancel₀ (aux_sym_2396 C a.1 a.2.2.1) ?_⟩
    unfold detComplexDef_3 at e
    rw [(c z).left_inv a.2.2.1] at e
    rw [mul_assoc, mul_comm (Ω x), e, mul_assoc, aux_sym_7353 C o a]
    ring
  refine ⟨fun z => if ∀ᶠ x in 𝓝 z, (aux_sym_211 (aux_decl_361 ψ x)).det = 0 then 0 else f z (c z z) / (aux_sym_211 (toP (c' z) (c' z (ψ z)))).det,
    ⟨hψ, fun z => ⟨_, _, p z, hl z, ?_⟩⟩, funext fun z => ?_⟩
  · have m := (p z).2.2.1
    by_cases t : ∀ᶠ x in 𝓝 z, (aux_sym_211 (aux_decl_361 ψ x)).det = 0
    · refine (AuxNs459.nhds_of_eventually_lem (g := fun _ => (0 : ℂ)) m ?_).eventually_nhds.mono fun y e => (differentiableAt_const 0).congr_of_eventuallyEq e
      filter_upwards [t.eventually_nhds, (c z).open_source.mem_nhds m] with x a b
      rw [(c z).left_inv b, if_pos a, mul_zero]
    · refine ((AuxNs459.nhds_of_eventually_lem (g := f z) m ?_).eventually_nhds.and (hf z)).mono fun y e => e.2.congr_of_eventuallyEq e.1
      have iff : ∀ x, Pair ψ (c z) (c' z) x → ((∀ᶠ x' in 𝓝 x, (aux_sym_211 (aux_decl_361 ψ x')).det = 0) ↔
          ∀ᶠ x' in 𝓝 x, (aux_sym_211 (fderiv ℝ (aux_decl_367 ψ (c z) (c' z)) (c z x'))).det = 0) := fun x a =>
        eventually_congr ((AuxNs459.aux_decl_609 hψ a).mono fun x' b => by
          rw [← mul_eq_zero_iff_right (aux_sym_2396 C b.1 b.2.2.1), aux_sym_7353 C o b, mul_eq_zero_iff_left (aux_sym_2396 C b.2.1 b.2.2.2)])
      have a : AnalyticAt ℂ (fun y => (aux_sym_211 (fderiv ℝ (aux_decl_367 ψ (c z) (c' z)) y)).det) (c z z) :=
        aux_sym_5420 n ℂ _ _ ((Eventually.eventually_nhds (hl z)).mono fun y e => AuxNs459.aux_sym_1335 C e)
      filter_upwards [aux_lem_537 a m fun q => t ((iff z (p z)).2 q), (D z).eventually_nhds] with x b e
      have s := e.self_of_nhds.1
      have u := fun q => b s.2.2.1 ((iff x s).1 q)
      rw [(c z).left_inv s.2.2.1, if_neg u, AuxNs459.aux_decl_951 s.2.2.1]
      exact aux_lem_361 C hψ e (D x) u
  · obtain ⟨a, -, e⟩ := (D z).self_of_nhds
    have := aux_sym_2396 C a.2.1 a.2.2.2
    refine mul_left_cancel₀ this (e.trans ?_)
    beta_reduce
    split_ifs with t
    · simp [t.self_of_nhds]
    · field_simp
end aux_sym_7646.aux_sym_8701
