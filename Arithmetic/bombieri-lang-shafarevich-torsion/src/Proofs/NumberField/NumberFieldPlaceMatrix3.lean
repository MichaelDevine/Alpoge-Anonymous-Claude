import Proofs.NumberField.NumberFieldPlaceMatrix5

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix
open scoped Classical

namespace AuxNs3313
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def subringDef_33 (w : FinitePlace F) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' ha hb := (FinitePlace.add_le w _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

def placeMatrixDef_2 (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i k, w (M i k) ≤ 1) :
    Matrix (Fin n) (Fin n) (subringDef_33 w) :=
  Matrix.of fun i k => ⟨M i k, hM i k⟩

lemma eq_of_place_matrix_lem_3 (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) : (subringDef_33 w).subtype.mapMatrix (placeMatrixDef_2 w M hM) = M := by
  ext i k; rfl

lemma matrix_le_of_place_lem_2 (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) (i k : Fin n) : w (M.adjugate i k) ≤ 1 := by
  rw [← eq_of_place_matrix_lem_3 w M hM, ← RingHom.map_adjugate]
  exact ((placeMatrixDef_2 w M hM).adjugate i k).2

lemma det_ne_zero_lem {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : placeMatrixDetDef_5 w U) : U.det ≠ 0 := by
  intro h
  have := hU.2
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma le_of_matrix_lem_6 {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : placeMatrixDetDef_5 w U) (i k : Fin n) : w (U⁻¹ i k) ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    hU.2, inv_one, one_mul]
  exact matrix_le_of_place_lem_2 w U hU.1 i k

lemma mem_of_matrix_lem_38 {w : FinitePlace F} {M : Matrix (Fin n) (Fin n) F}
    (hM : ∀ i k, w (M i k) ≤ 1) {y : Fin n → F} (hy : y ∈ placeDef_7 n w) :
    M *ᵥ y ∈ placeDef_7 n w := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact (subringDef_33 w).sum_mem fun j _ => (subringDef_33 w).mul_mem (hM i j) (hy j)

lemma iff_of_place_matrix_lem_2 {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : placeMatrixDetDef_5 w U) {y : Fin n → F} : U *ᵥ y ∈ placeDef_7 n w ↔ y ∈ placeDef_7 n w := by
  refine ⟨fun h => ?_, mem_of_matrix_lem_38 hU.1⟩
  have := mem_of_matrix_lem_38 (le_of_matrix_lem_6 hU) h
  rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne_zero_lem hU)),
    one_mulVec] at this

end AuxNs3313

open AuxNs3313 in
theorem aux_lem_32006 : AuxNs3313 := by
  intro F _ _ n w U B hU
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (det_ne_zero_lem hU)
  constructor
  · have hpre : placeMatrixComapDef w (U * B) = placeMatrixComapDef w B := by
      ext a
      simp only [placeMatrixComapDef, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply, ← mulVec_mulVec]
      exact iff_of_place_matrix_lem_2 hU
    show (placeDef_7 n w).relIndex (placeMatrixComapDef w (U * B)) = (placeDef_7 n w).relIndex (placeMatrixComapDef w B)
    rw [hpre]
  · let f : (Fin n → F) →+ (Fin n → F) := (Matrix.mulVecLin U).toAddMonoidHom
    have hf : Function.Surjective f := fun y =>
      ⟨U⁻¹ *ᵥ y, by simp [f, mulVec_mulVec, mul_nonsing_inv _ hunit]⟩
    have hpre : placeMatrixComapDef w (B * U) = (placeMatrixComapDef w B).comap f := by
      ext a
      simp [placeMatrixComapDef, f, mulVec_mulVec]
    have hint : placeDef_7 n w = (placeDef_7 n w).comap f := by
      ext a
      simp only [AddSubgroup.mem_comap, f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
      exact (iff_of_place_matrix_lem_2 hU).symm
    show (placeDef_7 n w).relIndex (placeMatrixComapDef w (B * U)) = (placeDef_7 n w).relIndex (placeMatrixComapDef w B)
    rw [hpre]
    conv_lhs => rw [hint]
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hf]

end aux_sym_5167.AuxNs1036
