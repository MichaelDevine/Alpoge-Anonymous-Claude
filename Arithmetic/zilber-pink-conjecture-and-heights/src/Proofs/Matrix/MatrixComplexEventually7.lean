import Proofs.Matrix.MatrixDetComplex32

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N.MatrixComplexNs4
open Matrix Complex Filter Topology aux_sym_6671.AuxStruct54 Metric

theorem aux_sym_2926 : aux_sym_10117 := fun _ a => a.aux_sym_2926.imp fun _ h _ ⟨t, ht, x, hx, e⟩ => ⟨t, ht, x, hx, e, h t ht x hx _ e⟩

theorem aux_sym_5452 : auxDef_4130 := fun D M κ _ θ 𝒯 _ _ B a x₀ h => by
  obtain ⟨Θ, aux_sym_5420, -, h_step_565, h0, e⟩ := B.ext a
  obtain ⟨u, v, hu, aux_sym_6589, aux_sym_6786, aux_sym_8367, s⟩ := generalized_tube_lemma (isCompact_closedBall (0 : Fin a.m → ℂ) 1)
    (isCompact_singleton (x := D.co D.y₀ x₀)) (isOpen_analyticAt ℂ Θ) fun p m => aux_sym_5420 p ⟨m.1, x₀, h, m.2.symm⟩
  obtain ⟨δ, d0, d⟩ := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).exists_thickening_subset_open hu aux_sym_6786
  rw [thickening_closedBall d0 zero_le_one] at d
  obtain ⟨δ', h_step_42966, d'⟩ := Metric.isOpen_iff.1 aux_sym_6589 _ (aux_sym_8367 rfl)
  have c : ∀ᶠ η : ℝ in 𝓝 0, Real.exp (Real.pi * η / M) < δ + 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using d0)
  obtain ⟨η, ⟨c1, c2, aux_sym_10146⟩, aux_sym_5940⟩ := (((c.and ((gt_mem_nhds h_step_42966).and (gt_mem_nhds h0))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨η, aux_sym_5940, Θ, fun p m => s ⟨d (ball_subset_ball c1.le m.1), d' (ball_subset_ball c2.le m.2)⟩,
    (e x₀ h).mono fun x k z y hz => k z y fun j => (neg_lt_neg aux_sym_10146).trans (hz j)⟩

end aux_sym_6671.N.MatrixComplexNs4
