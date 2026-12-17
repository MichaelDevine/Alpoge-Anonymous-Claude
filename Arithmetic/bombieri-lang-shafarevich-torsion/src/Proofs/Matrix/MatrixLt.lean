import Proofs.General.AuxLemmas648
import Proofs.General.AuxLemmas314


noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix AuxNs6654

theorem aux_lt_lem_1259 (g : ℕ) : 0 < auxDef_3654 g := by
  unfold auxDef_3654 auxDef_9002 aux_sym_3312
  exact lt_min (by positivity) (by norm_num)

theorem aux_le_lem_1683 (g : ℕ) : auxDef_3654 g ≤ 1 / 2 :=
  min_le_right _ _

theorem aux_lem_6064 (h : auxDef_8233) :
    auxDef_3968 :=
  fun g M hM => h g _ (aux_lt_lem_1259 g) M hM

theorem aux_lem_25122 (hS : matrixComplexExpDef_18)
    (hE : auxDef_2811) : auxDef_6725 :=
  hE hS

theorem aux_lt_lem_745 (hS : matrixComplexExpDef_18)
    (hE : auxDef_2811) :
    ∀ g : ℕ, 0 < 4 ∧ matrixComplexContinuousDef g 2 4 :=
  fun g => ⟨by norm_num, hE hS g 2 le_rfl⟩

theorem aux_lem_18320 (hL : auxDef_2395)
    (hV : auxDef_3861) (hQ : auxDef_5914)
    (hN : matrixDetComplexDef_18) (hInj : matrixComplexDef_144)
    (hnz : matrixComplexDef_55) : auxDef_5450 := by
  have aux_sym_4302 := hL hInj hnz
  have hV4 := hV aux_lem_30053 aux_lem_7549
    aux_lem_7488 aux_lem_21735
    aux_lem_27293 aux_lem_7801
  have h_step_53135 := hQ aux_lem_30053 hV4
  intro g M hM aux_sym_2075 γ hγ hcong τ hτ A h hθ
  obtain ⟨hunit, rfl⟩ :=
    aux_sym_4302 g M hM (dvd_trans (by norm_num : (6 : ℕ) ∣ 12) aux_sym_2075) γ hγ hcong τ hτ A h hθ
  have h0 := hN aux_sym_4302 h_step_53135 g M hM aux_sym_2075 γ hγ hcong τ hτ _ h hθ
  rw [h0, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hunit.ne_zero]

theorem aux_lt_lem_409 (hL : auxDef_2395)
    (hV : auxDef_3861) (hQ : auxDef_5914)
    (hN : matrixDetComplexDef_18) (hInj : matrixComplexDef_144)
    (hnz : matrixComplexDef_55) : ∀ g : ℕ, 0 < 12 ∧ matrixDetComplexDef_21 g 12 :=
  fun g => ⟨by norm_num, aux_lem_18320 hL hV hQ hN hInj hnz g⟩

theorem aux_lem_31774 (h4 : auxDef_6738) (hP : auxDef_3716)
    (hD : auxDef_9919) (hc : auxDef_5826) (hχ : auxDef_12488)
    (hF : auxDef_12620) (aux_sym_5944 : auxDef_13415)
    (hX : auxDef_3578) (aux_sym_5952 : auxDef_10731)
    (hS : auxDef_448) (hb : auxDef_13292) (hPL : auxDef_3385) :
    auxDef_2693 :=
  ⟨aux_sym_5944 h4 hD hc, hX h4 hc hχ, aux_sym_5952 h4 hc hF, hS, hb,
    hPL h4 hP (aux_sym_5944 h4 hD hc) (hX h4 hc hχ) (aux_sym_5952 h4 hc hF)⟩

end aux_sym_5167.aux_sym_6953

