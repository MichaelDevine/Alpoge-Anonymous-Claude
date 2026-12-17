import Proofs.General.AuxLemmas1257
import Proofs.General.AuxLemmas1016
import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq16
import Proofs.Matrix.MatrixDetTraceLe7

namespace aux_sym_5167.AuxNs404.AuxNs2272

open aux_sym_4157 AuxNs3019 AuxNs3019.AuxNs4284 AuxNs3019.AuxNs6114 aux_sym_5167.AuxNs105.aux_sym_66 NumberField Module Real

theorem aux_lem_26224 : auxDef_7105 :=
  aux_lem_18001 aux_lem_12242 aux_lem_30965 aux_lem_19793 aux_lem_31418
    aux_lem_18011 aux_lem_24176

theorem aux_lem_4414 : weierstrassNumberFieldPrimeDef_18 :=
  aux_lem_32998 aux_lem_20893 aux_lem_23397 aux_lem_31480 aux_lem_18219

theorem aux_lem_4619 (d : ℕ) : aux_sym_6738 d (1 / 50) (auxDef_5791 d 49) := by
  have h := aux_lem_6027 d 49
  norm_num at h ⊢
  exact h

theorem log_le_of_weierstrass_number_field_lem_3 (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (hΔ : W.Δ ≠ 0) (h_step_35176 : weierstrassRingHomComplexDef_3 W) (hp : p.Prime) (hN : weierstrassDef_14 W p) (c γ d : ℕ) (A : ℝ)
    (hγ : γ = 120) (hc : c = 10 ^ 700) (hd : finrank ℚ F = d)
    (hA : A = auxDef_5791 d 49) :
    (p : ℝ) ≤ auxDef_5059 + 2 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 50 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ :=
  aux_sym_10364.2.2 c γ d A (hc ▸ hγ ▸ aux_lem_26224.2) (hA ▸ aux_lem_4619 d) F hd W p hΔ h_step_35176 hp hN

end aux_sym_5167.AuxNs404.AuxNs2272
