import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open Filter Topology

namespace Arithmetic2.MilnorWood.Core.PolynomialRingsNs534.PolynomialRingsNs92

variable {X : Type} [TopologicalSpace X] {n : ℕ}

theorem polynomial_rings_mem_lem_320 (hS : IsMvpolyPolyDerivNeZeroPred) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {x : X}
    (hx : x ∈ U.Ω) : connectedComponentIn U.Ω x ∈ 𝓝[U.Ω] x := by
  have hSU := hS n X U hU
  have hΔ : MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1 x hx
  have hopen : IsOpen {ξ : Hyperbolic.Space2 n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (U.p x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hSU.2.2.1 (Metric.ball (U.p x) ε) Metric.isOpen_ball (convex_ball _ _)
    (fun ξ hξ => hball hξ)
  have hxf : x ∈ U.abs_le_lem_6 (U.p x) := ⟨hx, rfl⟩
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (Metric.mem_ball_self hε)).surjOn hxf
  have hloc := hSU.2.2.2.1 _ (σ i) (hσ i) (U.p x) (Metric.mem_ball_self hε)
  simp only at hi
  rw [hi] at hloc
  have hpx : ∀ᶠ y in 𝓝[U.Ω] x, U.p y ∈ Metric.ball (U.p x) ε :=
    (hSU.1 x hx).tendsto.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hconn : IsPreconnected (σ i '' Metric.ball (U.p x) ε) :=
    (convex_ball (U.p x) ε).isPreconnected.image _ (hσ i).2.1
  have hsub : σ i '' Metric.ball (U.p x) ε ⊆ connectedComponentIn U.Ω x :=
    hconn.subset_connectedComponentIn ⟨U.p x, Metric.mem_ball_self hε, hi⟩
      (by rintro _ ⟨ξ, hξ, rfl⟩; exact ((hσ i).2.2 ξ hξ).1)
  filter_upwards [hloc, hpx] with y hy hyb
  exact hsub ⟨U.p y, hyb, hy⟩

theorem polynomial_rings_prop_lem_1476 (hS : IsMvpolyPolyDerivNeZeroPred) {U : MatrixLinearNs626 X (n + 1)} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {c μ : ℕ} {x : X} (hx : x ∈ U.Ω)
    (h : U.ConvexMeasureNs280 c x μ) : (U.comp x).ConvexMeasureNs280 c x μ := by
  set K := connectedComponentIn U.Ω x
  have h_subset_hyp_24 : K ⊆ U.Ω := connectedComponentIn_subset _ _
  have hK : K ∈ 𝓝[U.Ω] x := polynomial_rings_mem_lem_320 hS hU hx
  obtain ⟨c', hc'⟩ := h
  refine ⟨c', fun l => ?_⟩
  obtain ⟨F, hF, hind⟩ := hc' l
  refine ⟨fun i => K.indicator (F i), fun i => ?_, fun a ha => hind a ?_⟩
  · obtain ⟨h_step_hyp_59684, -, C, hC⟩ := hF i
    refine ⟨fun O σ hσ => ?_, fun y hy => Set.indicator_of_notMem hy _, C, fun y hy => ?_⟩
    · have h_step_hyp_23708 : U.IsDiffOnDiffMemPred O σ := ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨h_subset_hyp_24 (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩
      refine (h_step_hyp_59684 O σ h_step_hyp_23708).congr fun ξ hξ => ?_
      simp only [Function.comp_apply]
      exact Set.indicator_of_mem (hσ.2.2 ξ hξ).1 _
    · have h_step_hyp_17542 : y ∈ K := hy
      show ‖K.indicator (F i) y‖ ^ 2 ≤ C * Real.exp (((l * c + c' : ℕ) : ℝ) * U.α y)
      rw [Set.indicator_of_mem h_step_hyp_17542]
      exact hC y (h_subset_hyp_24 h_step_hyp_17542)
  · obtain ⟨C, hC⟩ := ha
    refine ⟨C, ?_⟩
    filter_upwards [nhdsWithin_le_of_mem hK hC, hK] with z hz h_mem_hyp_3330
    have heq : (∑ i, a i • fun y => K.indicator (F i) y) z = (∑ i, a i • F i) z := by
      simp only [Finset.sum_apply, Pi.smul_apply, Set.indicator_of_mem h_mem_hyp_3330]
    rw [← heq]
    exact hz

end Arithmetic2.MilnorWood.Core.PolynomialRingsNs534.PolynomialRingsNs92
