import Proofs.Computability.Computable30
import Proofs.Computability.Computable56

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.E aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937

namespace AuxNs2824

theorem aux_mono_lem_76 : Monotone auxDef_4463 := fun _ _ h => ack_le_ack (by omega) (by omega)

theorem aux_le_lem_2514 (b : ℕ) : auxDef_13708 b ≤ auxDef_4463 b := ack_le_ack (by omega) le_rfl

end AuxNs2824

open AuxNs2824 in
theorem aux_lem_25995 : computableDef_40 → AuxNs2824 := by
  intro weak
  obtain ⟨h₀, hc⟩ := aux_decl_698 aux_sym_9577 aux_sym_10515 aux_lem_1948 aux_lem_2367
  have hA := aux_le_lem_3094
  generalize finsetSumDef_54 aux_sym_9577 aux_sym_10515 = G at h₀ hc hA
  have aux_sym_5867 : AuxNs5983 (aux_sym_1727^[4] G) AuxStruct276 := fun _ h => aux_lem_11921 aux_lem_18850 _ _ ⟨h₀, h⟩ hc
  have aux_sym_10633 := aux_lem_29972 aux_sym_6007 aux_lem_7616 (h₀.aux_sym_9103 4) (aux_lem_2562 aux_sym_5867)
  have h₈ := (h₀.aux_sym_9103 4).aux_sym_9103 4
  obtain ⟨hC, hle, -⟩ := aux_lem_8265.aux_sym_9406 aux_lem_7616.mono _ h₈
  refine ⟨⟨aux_mono_lem_76, fun b => (hC.2 b).trans (hA b)⟩, fun G' h => weak.2.2 G' fun b =>
    (aux_le_lem_2514 b).trans (h b), fun G' h => aux_sym_10633 G' fun b => ((hle b).trans (hA b)).trans (h b),
    fun G' h => aux_lem_10813 aux_sym_6007 aux_lem_7616 aux_lem_8265 h₈ aux_sym_10633 G' fun b => (hA b).trans (h b)⟩

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
