import Proofs.General.AuxLemmas1132

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477 aux_sym_5167.E.AuxNs6786 aux_sym_5167.AuxStruct14

theorem aux_le_lem_3512 (hD : auxDef_5225) (hK : auxDef_3860) (hS : AuxNs6874) (hB : AuxNs3671)
    (hA : AuxNs5566) (hT : AuxNs5187) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    auxDef_2982 auxDef_10945 d q t ≤ aux_sym_4157.aux_sym_8097 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) := by
  have h := hD d q t hq
  refine (hT d q t hq h (hA d q t hq h) (hS d q t hq h (hK d q t hq h))).trans (aux_lem_28060 3 ?_)
  have := hB d q t
  omega

theorem aux_lem_26140 (hD : auxDef_5225) (hK : auxDef_3860) (hS : AuxNs6874) (hB : AuxNs3671) (hM : AuxNs3037)
    (hF : AuxNs4462) (hA : AuxNs5566) (hT : AuxNs5187) (hC : cardDef_135 AuxStruct12 auxDef_10945) {q : ℕ}
    (hq : 3 ≤ q) (d t : ℕ) :
    numberFieldMvpolyFinrankDef_88 d q (1 / (t + 1)) (aux_sym_4157.aux_sym_8097 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (aux_le_lem_3512 hD hK hS hB hA hT hq d t)) (hF _ hC d q t hq)

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
