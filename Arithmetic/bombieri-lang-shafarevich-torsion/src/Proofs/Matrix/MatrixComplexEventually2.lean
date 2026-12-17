module

public import Proofs.Matrix.MatrixComplexEventually3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_22572 : auxDef_677 := by
  intro h_step_35790 hB hC g
  obtain ⟨aux_sym_8984, hMb, hb⟩ := hB g
  obtain ⟨aux_sym_2850, h_step_22929, hc⟩ := hC g
  refine ⟨aux_sym_8984 * aux_sym_2850, Nat.mul_pos hMb h_step_22929, fun M hM aux_sym_2075 τ z₀ hτ hz ε hε => ?_⟩
  obtain ⟨K, hK, hKs, O, hO, h_step_25852⟩ :=
    hb M hM (dvd_trans (Dvd.intro _ rfl) aux_sym_2075) τ z₀ hτ hz
  have hcc := hc M hM (dvd_trans (Dvd.intro_left _ rfl) aux_sym_2075) τ z₀ hτ hz
  let W : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) :=
    {p | ∀ᶠ q in nhds p, AuxNs1421 q.1 →
      ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), AuxNs1421 τ'' ∧
        aux_sym_534 M τ'' z' s' r' = aux_sym_534 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
        ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε}
  have h_step_51250 : IsOpen W := isOpen_setOfPred_eventually_nhds
  have h_step_5657 : IsCompact ((fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      aux_sym_534 M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W)) :=
    (hK.diff h_step_51250).image_of_continuousOn ((h_step_35790 g M).mono fun p hp => hKs p hp.1)
  have hp0 : matrixComplexDef_45 M τ z₀ ∉ (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      aux_sym_534 M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W) := by
    rintro ⟨p, ⟨h_step_48447, hpW⟩, hfp⟩
    exact hpW (hcc p (hKs p h_step_48447) hfp ε hε)
  refine ⟨O ∩ _, Filter.inter_mem hO (h_step_5657.isClosed.isOpen_compl.mem_nhds hp0), ?_⟩
  rintro τ' z s r hτ' ⟨h_step_30374, hxW⟩
  obtain ⟨p, h_step_48447, hfp⟩ := h_step_25852 τ' z s r hτ' h_step_30374
  have hpW : p ∈ W := by
    by_contra h
    exact hxW ⟨p, ⟨h_step_48447, h⟩, hfp⟩
  obtain ⟨τ'', z', s', r', h₁, h₂, h₃⟩ := Filter.Eventually.self_of_nhds hpW (hKs p h_step_48447)
  exact ⟨τ'', z', s', r', h₁, h₂.trans hfp, h₃⟩

end aux_sym_5167.aux_sym_6953
