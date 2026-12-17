import Proofs.Computability.Computable30
import Proofs.General.Sum8
import Proofs.General.Sum7

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 AuxNs47

namespace AuxNs1949

private theorem aux_lem_16341 {A : ℕ → ℕ} (hA : auxDef_7986 A) {n : ℕ} (hn : 0 < n) : aux_sym_141 A^[n] :=
  hA.2.2.1 _ fun _ => hA.1.aux_sym_3857 (i := 1) hn le_rfl

end AuxNs1949

open AuxNs1949 in
theorem aux_lem_15418 : AuxNs1949 := by
  intro A hA G' hG'
  have hG := hA.1
  have ke : numberFieldMvpolyCardDef_3 A^[99 ^ 1] :=
    AuxNs2937.aux_lem_7616.kernel _ _ (hG.aux_sym_1034 0 fun _ => le_rfl) (aux_lem_16341 hA (by positivity)).1.2.2.1
  have aux_sym_5656 : numberFieldMvpolyFinsetDef_2 A^[99 ^ 2] :=
    AuxNs2937.aux_lem_7616.relative _ _ (hG.aux_sym_1034 1 fun _ => le_rfl) ke
  exact AuxNs2937.aux_lem_7616.push AuxNs2937.aux_sym_6007.aux_sym_6266 AuxNs2937.aux_sym_6007.expansion _ _
    (hG.aux_sym_1034 2 fun b => (hG.aux_sym_1554 (i := 3) (by norm_num) b).trans (hG' b))
    (aux_lem_16341 hA (by positivity)).1.1 (aux_lem_16341 hA (by positivity)).2.1 aux_sym_5656

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
