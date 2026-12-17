import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

theorem aux_sym_8789 : auxDef_13268 := by
  intro K _ _ V
  refine ⟨fun D => AuxNs4727.aux_lem_7490 D V, fun D u h => ⟨AuxNs4727.aux_ne_zero_lem_173 h, ?_, fun u' => ?_, fun D' u' h' => ?_⟩,
    fun D u n => ?_, fun ι _ s u hs => ?_⟩
  all_goals simp only [AuxNs4727.aux_iff_lem_112] at *
  · rw [AuxNs4727.aux_eq_lem_3284, map_inv₀, h]
  · rw [h]
  · rw [AuxNs4727.aux_lem_32305, AuxNs4727.aux_eq_lem_4440, map_mul, map_div₀, h, h']
    exact ⟨rfl, rfl⟩
  · rw [AuxNs4727.aux_eq_lem_6359, map_pow]
    exact ⟨fun h => by rw [h], fun hn h => AuxNs4727.aux_eq_lem_90 hn.ne' h⟩
  · rw [AuxNs4727.finset_eq_lem_95 hs]

end aux_sym_5167.AuxNs6225.AuxNs18
