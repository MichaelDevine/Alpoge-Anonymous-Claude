module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open MvPolynomial

namespace AuxNs6622

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)

def matrixDetDef_14 (ρ : ι → MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  (Matrix.of fun i l : {i // i ∉ T} => pderiv l.1 (ρ i.1)).det

theorem mvpoly_matrix_lem_11 {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    aeval x (matrixDetDef_14 T ρ) =
      (Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1))).det := by
  rw [matrixDetDef_14, AlgHom.map_det]
  rfl

theorem sum_eq_lem_425 {F : Type} [Field F] (v a : ι → F) (aux_sym_6589 : ∀ l ∈ T, v l = 0) :
    ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l.1 * a l.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) fun l => v l * a l]
  simp [aux_sym_6589 _ (Subtype.prop _)]

theorem mvpoly_aeval_iff_lem_17 {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (matrixDetDef_14 T ρ) ≠ 0 := by
  rw [mvpoly_matrix_lem_11]
  set M := Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1)) with hM
  constructor
  · intro h aux_sym_6395
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr aux_sym_6395
    let v : ι → F := fun l => if hl : l ∈ T then 0 else u ⟨l, hl⟩
    have h_step_37996 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have aux_sym_6589 := h v h_step_37996 fun i hi => by
      rw [sum_eq_lem_425 T v _ h_step_37996]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    apply hu0
    funext l
    have := congrFun aux_sym_6589 l.1
    simpa [v, l.2] using this
  · intro aux_sym_6395 v h_step_37996 aux_sym_6589
    have hu : M.mulVec (fun l : {l // l ∉ T} => v l.1) = 0 := by
      funext i
      have := aux_sym_6589 i.1 i.2
      rw [sum_eq_lem_425 T v _ h_step_37996] at this
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 hu
    funext l
    by_cases hl : l ∈ T
    · exact h_step_37996 l hl
    · simpa using congrFun hu0 ⟨l, hl⟩

end AuxNs6622

open AuxNs6622 in
theorem aux_lem_20980 : AuxNs6622 := by
  intro ι K F _ _ _ T ρ w x hwx hw hx
  classical
  refine ⟨hw, (mvpoly_aeval_iff_lem_17 T ρ w).mpr fun h => ?_⟩
  exact (mvpoly_aeval_iff_lem_17 T ρ x).mp hx.2 (hwx _ h)

end aux_sym_5167.V.aux_sym_7037.Field
