import Proofs.Measure.MeasureIntegrableIntegral
import Proofs.Measure.MeasureIntegrableIntegralEq22
set_option autoImplicit false

namespace aux_sym_4033.aux_sym_8701
open Filter
theorem aux_lem_11820 : AuxNs263 → AuxNs417 → complexProdDef_18 → AuxNs267 → auxDef_5332 := by
  intro aux_sym_8186 aux_sym_5818 aux_sym_9180 cyc n S _ _ M g h a b le u
  obtain ⟨μ, hμ⟩ := aux_sym_5818 n
  obtain ⟨fin, lim⟩ := cyc n S M
  have t := fun P => (lim P u).norm.pow 2
  have := le_of_tendsto_of_tendsto' (t g) (((tendsto_finsetSum Finset.univ fun i _ => t (h i)).const_mul a).add ((t 1).const_mul b)) fun k => by
    obtain ⟨s, p, q, v, aux_sym_6589, e⟩ := fin k u
    obtain ⟨f, aux_sym_1305, hf⟩ := MeasureIntegrableNs5.aux_sym_2804 (μ := μ) (m := M.m) (m' := M.m') M.aux_sym_9170 (fun g h => ((aux_sym_8186 n S M).mm g h).2.1) p q v fun i j => MeasureIntegrableNs5.aux_sym_352 fun α β =>
      ⟨(hμ α β).1, by rw [aux_sym_9180 n S M α β _ _ (aux_sym_6589 j) (aux_sym_6589 i), (hμ α β).2]; simp only [DFunLike.coe_fn_eq]⟩
    rw [← e] at hf
    exact MeasureIntegrableNs5.aux_sym_94 aux_sym_1305 hf le
  simpa using this
end aux_sym_4033.aux_sym_8701
