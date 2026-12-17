import Proofs.General.AuxLemmas1378
import Proofs.Finset.LogNnrealFinset5

open scoped NNReal BigOperators
namespace aux_sym_5167.E.AuxNs430.aux_sym_8188.NnrealNs
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs430

theorem aux_lem_30532 : auxDef_13543 := by
  intro _hV h_step_14297 h_step_21272 hF
  obtain ⟨-, -, -, -, aux_sym_7634, -, h_step_10557, -, h_step_44589⟩ := hF
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
      hD hs aux_sym_1270
  obtain ⟨aux_sym_6142, aux_sym_7550⟩ := hk
  have aux_sym_9449 : (0 : ℝ) ≤ t := by
    have h1 := hB.fld_360.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact LogNnrealNs7.aux_sym_216 F S b C J t t a e p m s hN hB aux_sym_9449 le_rfl ha aux_sym_6142 aux_sym_7550 hH hρ hD aux_sym_1270
    (h_step_44589 n S.κ _ _ S.fld_2906 hI).2
    (aux_sym_7634 F S s hy hs).2.2.2
    (fun T hT hp => (h_step_10557 F S s a e p m T hn hαγ hL hy hR hI aux_sym_6142 hp hs hT).1)

end aux_sym_5167.E.AuxNs430.aux_sym_8188.NnrealNs
