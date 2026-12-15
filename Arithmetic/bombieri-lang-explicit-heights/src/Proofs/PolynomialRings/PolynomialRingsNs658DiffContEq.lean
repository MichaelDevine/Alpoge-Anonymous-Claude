import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs658
open Arithmetic2.Hyperbolic
variable {n : ℕ} (Z : CombinatoricsGraphNs30 n) {Ω : Set (Space2 (n + 1))} {root : Space2 (n + 1) → ℂ}

private theorem diff_cont_eq_lem_6 : Continuous fun q : Space2 (n + 1) => Fin.tail q :=
  continuous_pi fun i => continuous_apply i.succ

theorem polynomial_rings_eventually_of_diff_on_diff_lem (hS : LinearRecurrenceNs140) (h_step_hyp_61992 : IsOpen Ω) (witt_subspace_prop_of_mvpoly_poly_lem_138 : DifferentiableOn ℂ root Ω)
    (h_mem_hyp_2430 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.matrix_linear_nonempty_lem_12) {U : Set (Space2 n)} {t : Space2 n → ℂ} (ht : Z.IsDiffOnDiffMemPred U t)
    {q : Space2 (n + 1)} (hq : q ∈ Ω) (h_mem_hyp_3974 : Fin.tail q ∈ U) (hqt : root q = t (Fin.tail q)) :
    ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q') := by
  have hp : (Fin.tail q, root q) ∈ Z.matrix_linear_nonempty_lem_12 := h_mem_hyp_2430 q hq
  have h2 := (hS n 0 0 Z Fin.elim0).2.1 _ hp U t ht h_mem_hyp_3974 hqt.symm
  have hcont : ContinuousAt (fun q' : Space2 (n + 1) => (Fin.tail q', root q')) q :=
    diff_cont_eq_lem_6.continuousAt.prodMk (witt_subspace_prop_of_mvpoly_poly_lem_138.continuousOn.continuousAt (h_step_hyp_61992.mem_nhds hq))
  have hT : Tendsto (fun q' : Space2 (n + 1) => (Fin.tail q', root q')) (𝓝 q) (𝓝[Z.matrix_linear_nonempty_lem_12] (Fin.tail q, root q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont, Filter.eventually_of_mem (h_step_hyp_61992.mem_nhds hq) fun q' hq' => h_mem_hyp_2430 q' hq'⟩
  filter_upwards [hT.eventually h2] with q' h using h.symm

theorem polynomial_rings_exists_lem_442 (hS : LinearRecurrenceNs140) {p : Space2 n × ℂ} (hp : p ∈ Z.matrix_linear_nonempty_lem_12) :
    ∃ U t, Z.IsDiffOnDiffMemPred U t ∧ p.1 ∈ U ∧ t p.1 = p.2 := by
  obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
  obtain ⟨-, -, t, ht, htp, -⟩ := ha p hp
  refine ⟨_, t, ht, mem_ball_self ?_, htp⟩
  have hd : 0 < ‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600‖ := norm_pos_iff.mpr hp.2
  have hn : 0 ≤ matrixNormSumDef p.1 := Finset.sum_nonneg fun i _ => by positivity
  unfold CombinatoricsGraphNs30.abelian_heights_eq_lem_3072
  exact pow_pos (div_pos hd (pow_pos (by linarith) _)) _

private theorem polynomial_rings_eventually_of_diff_on_diff_lem_2 (hS : LinearRecurrenceNs140) (h_step_hyp_61992 : IsOpen Ω) (witt_subspace_prop_of_mvpoly_poly_lem_138 : DifferentiableOn ℂ root Ω)
    (h_mem_hyp_2430 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.matrix_linear_nonempty_lem_12) (w : Space2 n × ℂ → ℝ) {q : Space2 (n + 1)} (hq : q ∈ Ω) :
    ∃ U t, Z.IsDiffOnDiffMemPred U t ∧ Fin.tail q ∈ U ∧
      ∀ᶠ q' in 𝓝 q, w (Fin.tail q', root q') = w (Fin.tail q', t (Fin.tail q')) := by
  obtain ⟨U, t, ht, hU, polynomial_rings_le_lem_1402⟩ := polynomial_rings_exists_lem_442 Z hS (h_mem_hyp_2430 q hq)
  refine ⟨U, t, ht, hU, ?_⟩
  filter_upwards [polynomial_rings_eventually_of_diff_on_diff_lem Z hS h_step_hyp_61992 witt_subspace_prop_of_mvpoly_poly_lem_138 h_mem_hyp_2430 ht hq hU polynomial_rings_le_lem_1402.symm] with q' h
  rw [h]

private def poly_eq_lem_2 (q v : Space2 (n + 1)) : Space2 1 → Space2 (n + 1) :=
  fun s => q + (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) s

private theorem diff_on_diff_mem_lem (q v : Space2 (n + 1)) (s : Space2 1) : poly_eq_lem_2 q v s = q + s 0 • v := rfl

theorem polynomial_rings_eq_of_diff_on_diff_lem_2 (hS : LinearRecurrenceNs140) (hL : IsMatrixExistsPred148) (hP : IsConvexMeasureIffPred16) (h_step_hyp_61992 : IsOpen Ω)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : DifferentiableOn ℂ root Ω) (h_mem_hyp_2430 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.matrix_linear_nonempty_lem_12) {w : Space2 n × ℂ → ℝ}
    (hw : Z.IsMatrixLinearEqPred802 w) : IsConvexMeasureLePred104 Ω fun q => w (Fin.tail q, root q) := by
  set W : Space2 (n + 1) → ℝ := fun q => w (Fin.tail q, root q) with h_eq_hyp_5796
  have h_step_hyp_44462 : ConvexMeasureNs1542 Ω W := by
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨U, t, ht, hU, heq⟩ := polynomial_rings_eventually_of_diff_on_diff_lem_2 Z hS h_step_hyp_61992 witt_subspace_prop_of_mvpoly_poly_lem_138 h_mem_hyp_2430 w hq
      have hf : UpperSemicontinuousAt (fun ξ => w (ξ, t ξ)) (Fin.tail q) :=
        fun y hy => by
          have h0 := (hw U t ht).1.1 _ hU y hy
          rwa [nhdsWithin_eq_nhds.mpr (ht.1.mem_nhds hU)] at h0
      have hc : UpperSemicontinuousAt ((fun ξ => w (ξ, t ξ)) ∘ fun q : Space2 (n + 1) => Fin.tail q) q :=
        hf.comp diff_cont_eq_lem_6.continuousAt
      refine UpperSemicontinuousAt.upperSemicontinuousWithinAt _ ?_
      intro y hy
      have hy' : (fun ξ => w (ξ, t ξ)) (Fin.tail q) < y := by
        have h0 := heq.self_of_nhds
        change w (Fin.tail q, root q) < y at hy
        rw [h0] at hy; exact hy
      filter_upwards [hc y hy', heq] with q' h1 h2
      simp only [Function.comp_apply] at h1
      change w (Fin.tail q', root q') < y
      rw [h2]; exact h1
    · obtain ⟨U, t, ht, hU, heq⟩ := polynomial_rings_eventually_of_diff_on_diff_lem_2 Z hS h_step_hyp_61992 witt_subspace_prop_of_mvpoly_poly_lem_138 h_mem_hyp_2430 w hq
      obtain ⟨b, hb⟩ := (hw U t ht).1.2 _ hU
      refine ⟨b, ?_⟩
      filter_upwards [diff_cont_eq_lem_6.continuousAt.eventually hb, heq] with q' h1 h2
      rw [h_eq_hyp_5796]; dsimp only; rw [h2]; exact h1
  refine (hP (n + 1) Ω W h_step_hyp_61992 h_step_hyp_44462).mp ?_
  intro q hq ψ hψ hmax v
  obtain ⟨U, t, ht, hU, heq⟩ := polynomial_rings_eventually_of_diff_on_diff_lem_2 Z hS h_step_hyp_61992 witt_subspace_prop_of_mvpoly_poly_lem_138 h_mem_hyp_2430 w hq
  set f : Space2 n → ℝ := fun ξ => w (ξ, t ξ) with h_step_hyp_24744
  have h_step_hyp_62926 : IsConvexMeasureLePred104 U f := (hP n U f ht.1 (hw U t ht).1).mp (hw U t ht).2
  set ℓ : Space2 1 → Space2 n := fun s => Fin.tail q + s 0 • Fin.tail v with hℓ
  have h_cont_hyp_6 : Continuous ℓ := continuous_const.add ((continuous_apply 0).smul continuous_const)
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ball (0 : Space2 1) ε ⊆ ℓ ⁻¹' U :=
    Metric.isOpen_iff.mp (ht.1.preimage h_cont_hyp_6) 0 (by simpa [hℓ] using hU)
  set Ω₁ : Set (Space2 1) := ball 0 ε
  set u : Space2 1 → ℝ := f ∘ ℓ with h_step_hyp_42056
  have h_step_hyp_6198 : ∀ s, Fin.tail (poly_eq_lem_2 q v s) = ℓ s := fun s => rfl
  have h_step_hyp_7004 : ∀ (y₁ v₁ : Space2 1) (ζ : ℂ), ℓ (y₁ + ζ • v₁) = ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) := by
    intro y₁ v₁ ζ; ext i; simp only [hℓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have huw : ConvexMeasureNs1542 Ω₁ u := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have h1 : UpperSemicontinuousWithinAt f U (ℓ s) := h_step_hyp_62926.1.1 _ (hεU hs)
      intro y hy
      have := (h1 y hy)
      exact (h_cont_hyp_6.continuousWithinAt.tendsto_nhdsWithin (fun s' hs' => hεU hs')).eventually this
    · obtain ⟨b, hb⟩ := h_step_hyp_62926.1.2 _ (hεU hs)
      exact ⟨b, h_cont_hyp_6.continuousAt.eventually hb⟩
  have h_step_hyp_61232 : IsConvexMeasureLePred104 Ω₁ u := by
    refine ⟨huw, fun y₁ v₁ hdisc => ?_⟩
    have core_arithmetic_prop_lem_2620 : ∀ ζ ∈ closedBall (0 : ℂ) 1, ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) ∈ U := by
      intro ζ hζ; rw [← h_step_hyp_7004]; exact hεU (hdisc ζ hζ)
    have := h_step_hyp_62926.2 (ℓ y₁) (v₁ 0 • Fin.tail v) core_arithmetic_prop_lem_2620
    simpa only [h_step_hyp_42056, Function.comp_apply, h_step_hyp_7004] using this
  have h_eq_hyp_9210 : IsConvexMeasureLePred128 Ω₁ u := (hP 1 Ω₁ u isOpen_ball huw).mpr h_step_hyp_61232
  have hLc : Continuous (poly_eq_lem_2 q v) := by
    unfold poly_eq_lem_2; fun_prop
  have h_le_hyp_4022 : poly_eq_lem_2 q v 0 = q := by simp [diff_on_diff_mem_lem]
  have h_eq_hyp_2194 : ContDiff ℝ ∞ (ψ ∘ poly_eq_lem_2 q v) := by
    refine hψ.comp ?_
    unfold poly_eq_lem_2
    exact contDiff_const.add (ContinuousLinearMap.contDiff ((ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v).restrictScalars ℝ))
  have h_step_hyp_20306 : IsLocalMax (u - ψ ∘ poly_eq_lem_2 q v) 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : Space2 1), (W - ψ) (poly_eq_lem_2 q v s) ≤ (W - ψ) q := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, h_le_hyp_4022] at this
      exact this.eventually hmax
    have h2 : ∀ᶠ s in 𝓝 (0 : Space2 1), W (poly_eq_lem_2 q v s) = u s := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, h_le_hyp_4022] at this
      filter_upwards [this.eventually heq] with s hs
      exact hs
    have polynomial_rings_eq_lem_1442 : W q = u 0 := by
      have := heq.self_of_nhds
      simp only [h_step_hyp_42056, Function.comp_apply, hℓ, Pi.zero_apply, zero_smul, add_zero]
      exact this
    filter_upwards [h1, h2] with s hs1 det_eq_lem_132
    simp only [Pi.sub_apply, Function.comp_apply] at hs1 ⊢
    rw [← det_eq_lem_132, ← polynomial_rings_eq_lem_1442, h_le_hyp_4022]; exact hs1
  have key := h_eq_hyp_9210 0 (mem_ball_self hε) (ψ ∘ poly_eq_lem_2 q v) h_eq_hyp_2194 h_step_hyp_20306 (Pi.single 0 1)
  have hchain := hL.2.1 (Space2 1) (Space2 (n + 1)) ψ (poly_eq_lem_2 q v) 0 (Pi.single 0 1)
    ((hψ.contDiffAt).of_le (by simp)) (by
      unfold poly_eq_lem_2
      exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _))
  have hd : fderiv ℂ (poly_eq_lem_2 q v) 0 (Pi.single 0 1) = v := by
    have : HasFDerivAt (poly_eq_lem_2 q v) (ContinuousLinearMap.smulRight
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) 0 := by
      unfold poly_eq_lem_2
      exact (ContinuousLinearMap.hasFDerivAt _).const_add q
    rw [this.fderiv]; simp
  rw [hchain, h_le_hyp_4022, hd] at key
  exact key

end Arithmetic2.Hyperbolic.PolynomialRingsNs658
