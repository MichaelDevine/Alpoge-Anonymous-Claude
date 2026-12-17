import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

theorem aux_lem_15375 : auxDef_9906 := by
  intro aux_sym_5944 hM hA hC hR k F _ _ _ hK
  obtain ⟨x, hx, -⟩ := hK.aux_sym_1031
  have hnc : ∀ c d : k, x - algebraMap k F c ≠ algebraMap k F d := by
    intro c d h
    apply hx
    rw [sub_eq_iff_eq_add] at h
    rw [h, ← map_add]
    exact isAlgebraic_algebraMap _
  choose f hf using fun c : k => aux_sym_5944 k F (x - algebraMap k F c) (hnc c)
  haveI := hK.fld_78
  have hinj : Function.Injective f := by
    intro c c' h
    have h1 := hf c
    have h2 := hf c'
    rw [h] at h1
    have g1 : (f c').aux_decl_218 1 (x - algebraMap k F c) := Or.inr (by omega)
    have g2 : (f c').aux_decl_218 1 (x - algebraMap k F c') := Or.inr (by omega)
    have aux_sym_8244 := (f c').aux_sym_3675 hM hA g1 g2
    have e : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
      rw [map_sub]; ring
    rw [e] at aux_sym_8244
    exact (sub_eq_zero.mp ((f c').eq_zero_of_alg_hom_lem_28 hC aux_sym_8244)).symm
  exact Infinite.of_injective f hinj

end aux_sym_5167.AuxNs6291
