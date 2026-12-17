import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MeasureMvpolyNs10
open aux_sym_5167.AuxNs5459
variable {n : ℕ} (Z : aux_sym_280 n) {Ω : Set (AuxStruct22 (n + 1))} {root : AuxStruct22 (n + 1) → ℂ}

private theorem continuous_lem_144 : Continuous fun q : AuxStruct22 (n + 1) => Fin.tail q :=
  continuous_pi fun i => continuous_apply i.succ

theorem eventually_nhds_eq_of_complex_lem_7 (hS : AuxNs5779) (h_step_54887 : IsOpen Ω) (aux_sym_5102 : DifferentiableOn ℂ root Ω)
    (h_step_31441 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.aux_sym_8060) {U : Set (AuxStruct22 n)} {t : AuxStruct22 n → ℂ} (ht : Z.auxDef_2664 U t)
    {q : AuxStruct22 (n + 1)} (hq : q ∈ Ω) (h_step_51167 : Fin.tail q ∈ U) (hqt : root q = t (Fin.tail q)) :
    ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q') := by
  have hp : (Fin.tail q, root q) ∈ Z.aux_sym_8060 := h_step_31441 q hq
  have h2 := (hS n 0 0 Z Fin.elim0).2.1 _ hp U t ht h_step_51167 hqt.symm
  have hcont : ContinuousAt (fun q' : AuxStruct22 (n + 1) => (Fin.tail q', root q')) q :=
    continuous_lem_144.continuousAt.prodMk (aux_sym_5102.continuousOn.continuousAt (h_step_54887.mem_nhds hq))
  have hT : Tendsto (fun q' : AuxStruct22 (n + 1) => (Fin.tail q', root q')) (𝓝 q) (𝓝[Z.aux_sym_8060] (Fin.tail q, root q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont, Filter.eventually_of_mem (h_step_54887.mem_nhds hq) fun q' hq' => h_step_31441 q' hq'⟩
  filter_upwards [hT.eventually h2] with q' h using h.symm

theorem eq_of_complex_lem_541 (hS : AuxNs5779) {p : AuxStruct22 n × ℂ} (hp : p ∈ Z.aux_sym_8060) :
    ∃ U t, Z.auxDef_2664 U t ∧ p.1 ∈ U ∧ t p.1 = p.2 := by
  obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
  obtain ⟨-, -, t, ht, htp, -⟩ := ha p hp
  refine ⟨_, t, ht, mem_ball_self ?_, htp⟩
  have hd : 0 < ‖MvPolynomial.eval p.1 Z.aux_sym_8326‖ := norm_pos_iff.mpr hp.2
  have hn : 0 ≤ aux_sym_1914 p.1 := Finset.sum_nonneg fun i _ => by positivity
  unfold aux_sym_280.aux_sym_10411
  exact pow_pos (div_pos hd (pow_pos (by linarith) _)) _

private theorem of_complex_lem_758 (hS : AuxNs5779) (h_step_54887 : IsOpen Ω) (aux_sym_5102 : DifferentiableOn ℂ root Ω)
    (h_step_31441 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.aux_sym_8060) (w : AuxStruct22 n × ℂ → ℝ) {q : AuxStruct22 (n + 1)} (hq : q ∈ Ω) :
    ∃ U t, Z.auxDef_2664 U t ∧ Fin.tail q ∈ U ∧
      ∀ᶠ q' in 𝓝 q, w (Fin.tail q', root q') = w (Fin.tail q', t (Fin.tail q')) := by
  obtain ⟨U, t, ht, hU, aux_sym_8012⟩ := eq_of_complex_lem_541 Z hS (h_step_31441 q hq)
  refine ⟨U, t, ht, hU, ?_⟩
  filter_upwards [eventually_nhds_eq_of_complex_lem_7 Z hS h_step_54887 aux_sym_5102 h_step_31441 ht hq hU aux_sym_8012.symm] with q' h
  rw [h]

private def aux_sym_215 (q v : AuxStruct22 (n + 1)) : AuxStruct22 1 → AuxStruct22 (n + 1) :=
  fun s => q + (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) s

private theorem aux_eq_lem_2428 (q v : AuxStruct22 (n + 1)) (s : AuxStruct22 1) : aux_sym_215 q v s = q + s 0 • v := rfl

theorem of_complex_deriv_lem_24 (hS : AuxNs5779) (hL : matrixComplexAnalyticDef_2) (hP : auxDef_10703) (h_step_54887 : IsOpen Ω)
    (aux_sym_5102 : DifferentiableOn ℂ root Ω) (h_step_31441 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.aux_sym_8060) {w : AuxStruct22 n × ℂ → ℝ}
    (hw : Z.complexDef_258 w) : complexDistDef_23 Ω fun q => w (Fin.tail q, root q) := by
  set W : AuxStruct22 (n + 1) → ℝ := fun q => w (Fin.tail q, root q) with h_step_33335
  have h_step_39268 : AuxNs4801 Ω W := by
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨U, t, ht, hU, heq⟩ := of_complex_lem_758 Z hS h_step_54887 aux_sym_5102 h_step_31441 w hq
      have hf : UpperSemicontinuousAt (fun ξ => w (ξ, t ξ)) (Fin.tail q) :=
        fun y hy => by
          have h0 := (hw U t ht).1.1 _ hU y hy
          rwa [nhdsWithin_eq_nhds.mpr (ht.1.mem_nhds hU)] at h0
      have hc : UpperSemicontinuousAt ((fun ξ => w (ξ, t ξ)) ∘ fun q : AuxStruct22 (n + 1) => Fin.tail q) q :=
        hf.comp continuous_lem_144.continuousAt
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
    · obtain ⟨U, t, ht, hU, heq⟩ := of_complex_lem_758 Z hS h_step_54887 aux_sym_5102 h_step_31441 w hq
      obtain ⟨b, hb⟩ := (hw U t ht).1.2 _ hU
      refine ⟨b, ?_⟩
      filter_upwards [continuous_lem_144.continuousAt.eventually hb, heq] with q' h1 h2
      rw [h_step_33335]; dsimp only; rw [h2]; exact h1
  refine (hP (n + 1) Ω W h_step_54887 h_step_39268).mp ?_
  intro q hq ψ hψ hmax v
  obtain ⟨U, t, ht, hU, heq⟩ := of_complex_lem_758 Z hS h_step_54887 aux_sym_5102 h_step_31441 w hq
  set f : AuxStruct22 n → ℝ := fun ξ => w (ξ, t ξ) with h_step_21895
  have h_step_55706 : complexDistDef_23 U f := (hP n U f ht.1 (hw U t ht).1).mp (hw U t ht).2
  set ℓ : AuxStruct22 1 → AuxStruct22 n := fun s => Fin.tail q + s 0 • Fin.tail v with hℓ
  have h_step_1867 : Continuous ℓ := continuous_const.add ((continuous_apply 0).smul continuous_const)
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ball (0 : AuxStruct22 1) ε ⊆ ℓ ⁻¹' U :=
    Metric.isOpen_iff.mp (ht.1.preimage h_step_1867) 0 (by simpa [hℓ] using hU)
  set Ω₁ : Set (AuxStruct22 1) := ball 0 ε
  set u : AuxStruct22 1 → ℝ := f ∘ ℓ with h_step_37092
  have h_step_5402 : ∀ s, Fin.tail (aux_sym_215 q v s) = ℓ s := fun s => rfl
  have h_step_6137 : ∀ (y₁ v₁ : AuxStruct22 1) (ζ : ℂ), ℓ (y₁ + ζ • v₁) = ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) := by
    intro y₁ v₁ ζ; ext i; simp only [hℓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have huw : AuxNs4801 Ω₁ u := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have h1 : UpperSemicontinuousWithinAt f U (ℓ s) := h_step_55706.1.1 _ (hεU hs)
      intro y hy
      have := (h1 y hy)
      exact (h_step_1867.continuousWithinAt.tendsto_nhdsWithin (fun s' hs' => hεU hs')).eventually this
    · obtain ⟨b, hb⟩ := h_step_55706.1.2 _ (hεU hs)
      exact ⟨b, h_step_1867.continuousAt.eventually hb⟩
  have h_step_54177 : complexDistDef_23 Ω₁ u := by
    refine ⟨huw, fun y₁ v₁ hdisc => ?_⟩
    have aux_sym_7472 : ∀ ζ ∈ closedBall (0 : ℂ) 1, ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) ∈ U := by
      intro ζ hζ; rw [← h_step_6137]; exact hεU (hdisc ζ hζ)
    have := h_step_55706.2 (ℓ y₁) (v₁ 0 • Fin.tail v) aux_sym_7472
    simpa only [h_step_37092, Function.comp_apply, h_step_6137] using this
  have h_step_52692 : auxDef_12526 Ω₁ u := (hP 1 Ω₁ u isOpen_ball huw).mpr h_step_54177
  have hLc : Continuous (aux_sym_215 q v) := by
    unfold aux_sym_215; fun_prop
  have h_step_14704 : aux_sym_215 q v 0 = q := by simp [aux_eq_lem_2428]
  have h_step_12703 : ContDiff ℝ ∞ (ψ ∘ aux_sym_215 q v) := by
    refine hψ.comp ?_
    unfold aux_sym_215
    exact contDiff_const.add (ContinuousLinearMap.contDiff ((ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v).restrictScalars ℝ))
  have h_step_17963 : IsLocalMax (u - ψ ∘ aux_sym_215 q v) 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : AuxStruct22 1), (W - ψ) (aux_sym_215 q v s) ≤ (W - ψ) q := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, h_step_14704] at this
      exact this.eventually hmax
    have h2 : ∀ᶠ s in 𝓝 (0 : AuxStruct22 1), W (aux_sym_215 q v s) = u s := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, h_step_14704] at this
      filter_upwards [this.eventually heq] with s hs
      exact hs
    have aux_sym_2439 : W q = u 0 := by
      have := heq.self_of_nhds
      simp only [h_step_37092, Function.comp_apply, hℓ, Pi.zero_apply, zero_smul, add_zero]
      exact this
    filter_upwards [h1, h2] with s hs1 aux_sym_4074
    simp only [Pi.sub_apply, Function.comp_apply] at hs1 ⊢
    rw [← aux_sym_4074, ← aux_sym_2439, h_step_14704]; exact hs1
  have key := h_step_52692 0 (mem_ball_self hε) (ψ ∘ aux_sym_215 q v) h_step_12703 h_step_17963 (Pi.single 0 1)
  have hchain := hL.2.1 (AuxStruct22 1) (AuxStruct22 (n + 1)) ψ (aux_sym_215 q v) 0 (Pi.single 0 1)
    ((hψ.contDiffAt).of_le (by simp)) (by
      unfold aux_sym_215
      exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _))
  have hd : fderiv ℂ (aux_sym_215 q v) 0 (Pi.single 0 1) = v := by
    have : HasFDerivAt (aux_sym_215 q v) (ContinuousLinearMap.smulRight
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) 0 := by
      unfold aux_sym_215
      exact (ContinuousLinearMap.hasFDerivAt _).const_add q
    rw [this.fderiv]; simp
  rw [hchain, h_step_14704, hd] at key
  exact key

end aux_sym_5167.AuxNs5459.MeasureMvpolyNs10
