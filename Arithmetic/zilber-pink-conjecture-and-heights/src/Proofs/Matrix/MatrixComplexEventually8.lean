import Mathlib
import Proofs.Convex.ConvexMvpolyPoly10
import Proofs.MvPolynomial.MvpolyMatrixDetEq10
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_26707 : auxDef_3672 := by
  intro aux_sym_4079 aux_sym_3677 G m _ U f hsep v aux_sym_6589 hinj
  obtain ⟨ψ, hψ, h1, -⟩ := aux_sym_3677 _ (fun y p => U.x y (f p)) v
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.aux_sym_5420 v aux_sym_6589) _) hinj
  obtain ⟨N, hN, h_step_10895, h_step_54789⟩ := _root_.eventually_nhds_iff.1 h1
  obtain ⟨K, hK1, hK2, h_step_2971⟩ := U.proper _ (isCompact_closedBall (U.x v) 1)
  have hO : IsOpen {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, auxDef_2809 γ y ∈ N} := isOpen_iff_mem_nhds.2 fun y ⟨hy, γ, hγ, h⟩ =>
    Filter.Eventually.and (U.isOpen.mem_nhds hy)
      ((((aux_sym_4079 G y).2 γ (U.aux_sym_8917 γ hγ y hy)).1.continuousAt.eventually (h_step_10895.mem_nhds h)).mono fun _ h => ⟨γ, hγ, h⟩)
  have hc := ((hK2.diff hO).image_of_continuousOn (U.aux_sym_5420.continuousOn.mono fun _ h => hK1 h.1)).isClosed
  refine ⟨ψ, hψ, hN v h_step_54789, ?_⟩
  filter_upwards [closedBall_mem_nhds (U.x v) one_pos, hc.isOpen_compl.mem_nhds (by
    rintro ⟨y, hy, h⟩
    obtain ⟨γ, hγ, h2⟩ := hsep y (hK1 hy.1) v aux_sym_6589 h
    exact hy.2 ⟨hK1 hy.1, γ, hγ, h2 ▸ h_step_54789⟩)]
  rintro _ h2 h3 ⟨y, hy, rfl⟩
  obtain ⟨γ, hγ, h4⟩ := h_step_2971 y hy h2
  obtain ⟨h5, δ, hδ, aux_sym_10106⟩ : auxDef_2809 γ y ∈ {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, auxDef_2809 γ y ∈ N} :=
    by_contra fun h => h3 ⟨_, ⟨h4, h⟩, (U.aux_sym_940 γ hγ y hy).2⟩
  rw [← (U.aux_sym_940 γ hγ y hy).2, ← (U.aux_sym_940 δ hδ _ h5).2]
  exact congrArg U.x (hN _ aux_sym_10106)

end aux_sym_2832.aux_sym_5475
