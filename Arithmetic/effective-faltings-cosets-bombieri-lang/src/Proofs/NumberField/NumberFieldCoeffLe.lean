import Proofs.General.AuxLemmas1145

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477

namespace AuxNs3037

private theorem aux_sym_1094 (F : Type) [Field F] [NumberField F] (x : NumberField.RingOfIntegers F) (B : ℝ)
    (hB : aux_sym_5167.aux_sym_349.aux_sym_2211 x ≤ B) : 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F + B := by
  have h1 := aux_sym_5167.aux_sym_349.aux_le_lem_4573 F
  have h2 : 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 x := by
    unfold aux_sym_5167.aux_sym_349.aux_sym_2211
    exact Real.log_nonneg (le_max_left _ _)
  linarith

end AuxNs3037

theorem aux_lem_26055 : AuxNs3037 := by
  intro d q δ A A' hA hF F _ _ hd G hG hsq B hB a b hb h0 hh
  apply hF F hd G hG hsq B hB a b hb h0
  exact le_trans (mul_le_mul_of_nonneg_right hA (AuxNs3037.aux_sym_1094 F (G.coeff 0) B (hB 0))) hh

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
