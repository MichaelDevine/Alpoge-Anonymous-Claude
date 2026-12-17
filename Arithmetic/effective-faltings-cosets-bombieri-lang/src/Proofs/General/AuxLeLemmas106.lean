import Proofs.General.AuxLemmas1145

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477 aux_sym_5167.E.AuxNs6786

theorem aux_le_lem_1966 (hD : auxDef_5225) (hK : auxDef_3860) (hS : AuxNs6874) (hT : auxDef_7083)
    (hB : AuxNs3671) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    auxDef_10759 d q t ≤ aux_sym_4157.aux_sym_8097 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) := by
  have h := hD d q t hq
  exact (hT d q t hq (hS d q t hq h (hK d q t hq h))).trans (aux_lem_28060 9 (hB d q t))

theorem aux_lem_2027 (hD : auxDef_5225) (hK : auxDef_3860) (hS : AuxNs6874) (hT : auxDef_7083)
    (hB : AuxNs3671) (hM : AuxNs3037) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ)
    (hF : numberFieldMvpolyFinrankDef_88 d q (1 / (t + 1)) (auxDef_10759 d q t)) :
    numberFieldMvpolyFinrankDef_88 d q (1 / (t + 1)) (aux_sym_4157.aux_sym_8097 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (aux_le_lem_1966 hD hK hS hT hB hq d t)) hF

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
