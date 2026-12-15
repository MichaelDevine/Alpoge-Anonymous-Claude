module

public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred196

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_17438 : IsCoreArithmeticEqPred102 := by
  intro h_step_hyp_40530 hB hC g
  obtain ⟨MatrixLinearNs2340, hMb, hb⟩ := hB g
  obtain ⟨abelianHeightsDef_240, h_ne_zero_hyp_806, hc⟩ := hC g
  refine ⟨MatrixLinearNs2340 * abelianHeightsDef_240, Nat.mul_pos hMb h_ne_zero_hyp_806, fun M hM log_height_le_lem_26 τ z₀ hτ hz ε hε => ?_⟩
  obtain ⟨K, hK, hKs, O, hO, h_step_hyp_29270⟩ :=
    hb M hM (dvd_trans (Dvd.intro _ rfl) log_height_le_lem_26) τ z₀ hτ hz
  have hcc := hc M hM (dvd_trans (Dvd.intro_left _ rfl) log_height_le_lem_26) τ z₀ hτ hz
  let W : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) :=
    {p | ∀ᶠ q in nhds p, Siegel q.1 →
      ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), Siegel τ'' ∧
        matrixDef_34 M τ'' z' s' r' = matrixDef_34 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
        ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε}
  have h_eq_hyp_8942 : IsOpen W := isOpen_setOfPred_eventually_nhds
  have h_step_hyp_6472 : IsCompact ((fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      matrixDef_34 M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W)) :=
    (hK.diff h_eq_hyp_8942).image_of_continuousOn ((h_step_hyp_40530 g M).mono fun p hp => hKs p hp.1)
  have hp0 : matrixDef_232 M τ z₀ ∉ (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      matrixDef_34 M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W) := by
    rintro ⟨p, ⟨h_nat_deg_eq_hyp_32, hpW⟩, hfp⟩
    exact hpW (hcc p (hKs p h_nat_deg_eq_hyp_32) hfp ε hε)
  refine ⟨O ∩ _, Filter.inter_mem hO (h_step_hyp_6472.isClosed.isOpen_compl.mem_nhds hp0), ?_⟩
  rintro τ' z s r hτ' ⟨h_eq_hyp_5250, hxW⟩
  obtain ⟨p, h_nat_deg_eq_hyp_32, hfp⟩ := h_step_hyp_29270 τ' z s r hτ' h_eq_hyp_5250
  have hpW : p ∈ W := by
    by_contra h
    exact hxW ⟨p, ⟨h_nat_deg_eq_hyp_32, h⟩, hfp⟩
  obtain ⟨τ'', z', s', r', h₁, h₂, h₃⟩ := Filter.Eventually.self_of_nhds hpW (hKs p h_nat_deg_eq_hyp_32)
  exact ⟨τ'', z', s', r', h₁, h₂.trans hfp, h₃⟩

end Arithmetic2.AbelianHeights
