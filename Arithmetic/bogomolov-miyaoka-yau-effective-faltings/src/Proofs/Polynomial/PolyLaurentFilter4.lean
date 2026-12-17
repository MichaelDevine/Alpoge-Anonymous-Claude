import Proofs.Polynomial.PolyLaurentMatrixNe
import Proofs.Polynomial.PolyLaurentDetEq

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem aux_lem_937 : auxDef_1170 := fun hG hF A γ k φ f hA hk hφ hf =>
  ⟨poly_complex_exists_lem_2 hF hA hk hφ hf,
    fun _ _ _ T hM => det_eval_eq_of_poly_lem ((hF A γ k φ f hA hk hφ hf).2.2.1 T) hM,
    fun _ _ hD hb => hD.aux_lem_5700 hF hA hk hφ hf hb,
    fun _ _ i _ _ hB hm hm' hD hD' => poly_complex_eq_of_laurent_lem hG hF i hA hB hk hφ hf hm hm' hD hD'⟩

end aux_sym_5167.aux_sym_7962.AuxNs5282
