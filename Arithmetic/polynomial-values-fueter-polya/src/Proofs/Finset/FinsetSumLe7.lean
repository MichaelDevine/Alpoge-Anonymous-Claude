module
public import Proofs.General.Sum9

@[expose] public section

namespace aux_sym_5167.aux_sym_9420.aux_sym_5258

namespace AuxNs6843

theorem aux_le_lem_2662 {Ω Ω' e Δ Δ' : ℝ} (h : Ω + e ≤ Δ) (h' : Ω' + e ≤ Δ') (hΔ : 0 ≤ Δ) (h_step_49070 : 0 ≤ Δ') :
    max 0 (Ω - Ω') ≤ Δ + Δ' - Ω' - e :=
  max_le (by linarith) (by linarith)

end AuxNs6843

theorem aux_lem_1241 : AuxNs6843 := by
  intro W _ wt Ω Ω' e Δ Δ' A hwt _ h_step_27742 h h' hΔ h_step_49070 hA
  have hle : ∑ w, wt w * max 0 (Ω w - Ω' w) ≤ ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) :=
    Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (AuxNs6843.aux_le_lem_2662 (h w) (h' w) (hΔ w) (h_step_49070 w)) (hwt w)
  have hsplit : ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) =
      ∑ w, wt w * Δ w + ∑ w, wt w * Δ' w - ∑ w, wt w * Ω' w - ∑ w, wt w * e w := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

end aux_sym_5167.aux_sym_9420.aux_sym_5258
