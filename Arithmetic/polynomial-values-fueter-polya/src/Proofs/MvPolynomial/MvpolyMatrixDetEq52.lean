module
public import Proofs.Derivation.DerivationMvpolyMatrixMem

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs32

private theorem sum_eq_of_finset_lem_127 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem aux_lem_23527 : mvpolyDetFinsetDef := by
  intro ι F _ _ _ T ρ x hx aux_sym_6395
  set M := (mvpolyMatrixFinsetDef_7 T ρ).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← aux_sym_6395, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sum_eq_of_finset_lem_127 T _ fun l hl => by simp [w, hl]]
    have h_step_41242 := congrFun aux_sym_6589 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, mvpolyMatrixFinsetDef_7, Matrix.of_apply,
      Pi.zero_apply] at h_step_41242
    rw [← h_step_41242]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine aux_sym_10642 (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
