module
public import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolyMvpoly

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs10

private theorem abelian_heights_prop_of_sum_lem_8 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem polynomial_rings_eq_lem_5246 : MvpolyPolyDetStruct8 := by
  intro ι F _ _ _ T ρ x hx diff_det_eq_of_matrix_lem_6
  set M := (mvpolyPolyMatrixDef_160 T ρ).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← diff_det_eq_of_matrix_lem_6, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [abelian_heights_prop_of_sum_lem_8 T _ fun l hl => by simp [w, hl]]
    have h_eq_hyp_7176 := congrFun core_arithmetic_eq_lem_15176 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, mvpolyPolyMatrixDef_160, Matrix.of_apply,
      Pi.zero_apply] at h_eq_hyp_7176
    rw [← h_eq_hyp_7176]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine abs_sum_le_lem_246 (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
