import Proofs.WittSubspace.FixedDegreeDefsFinPlace6

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix
open scoped Classical

namespace WittSubspaceNs542
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def finPlaceDef_16 (w : FinitePlace F) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' ha hb := (FinitePlace.add_le w _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

def matrixFinPlaceMatrixDef (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i k, w (M i k) ≤ 1) :
    Matrix (Fin n) (Fin n) (finPlaceDef_16 w) :=
  Matrix.of fun i k => ⟨M i k, hM i k⟩

lemma matrix_eq_of_fin_place_lem (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) : (finPlaceDef_16 w).subtype.mapMatrix (matrixFinPlaceMatrixDef w M hM) = M := by
  ext i k; rfl

lemma witt_subspace_le_of_fin_place_matrix_lem_4 (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) (i k : Fin n) : w (M.adjugate i k) ≤ 1 := by
  rw [← matrix_eq_of_fin_place_lem w M hM, ← RingHom.map_adjugate]
  exact ((matrixFinPlaceMatrixDef w M hM).adjugate i k).2

lemma det_ne_zero_of_fin_place_matrix_lem {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : IsMatrixDetFinPlaceLePred w U) : U.det ≠ 0 := by
  intro h
  have := hU.2
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma witt_subspace_le_of_fin_place_matrix_lem {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : IsMatrixDetFinPlaceLePred w U) (i k : Fin n) : w (U⁻¹ i k) ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    hU.2, inv_one, one_mul]
  exact witt_subspace_le_of_fin_place_matrix_lem_4 w U hU.1 i k

lemma witt_subspace_mem_of_fin_place_matrix_lem {w : FinitePlace F} {M : Matrix (Fin n) (Fin n) F}
    (hM : ∀ i k, w (M i k) ≤ 1) {y : Fin n → F} (hy : y ∈ finPlaceDef_6 n w) :
    M *ᵥ y ∈ finPlaceDef_6 n w := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact (finPlaceDef_16 w).sum_mem fun j _ => (finPlaceDef_16 w).mul_mem (hM i j) (hy j)

lemma witt_subspace_iff_of_fin_place_matrix_lem_2 {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : IsMatrixDetFinPlaceLePred w U) {y : Fin n → F} : U *ᵥ y ∈ finPlaceDef_6 n w ↔ y ∈ finPlaceDef_6 n w := by
  refine ⟨fun h => ?_, witt_subspace_mem_of_fin_place_matrix_lem hU.1⟩
  have := witt_subspace_mem_of_fin_place_matrix_lem (witt_subspace_le_of_fin_place_matrix_lem hU) h
  rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne_zero_of_fin_place_matrix_lem hU)),
    one_mulVec] at this

end WittSubspaceNs542

open WittSubspaceNs542 in
theorem det_eq_lem_370 : WittSubspaceNs542 := by
  intro F _ _ n w U B hU
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_fin_place_matrix_lem hU)
  constructor
  · have hpre : finPlaceMatrixFinPlaceDef w (U * B) = finPlaceMatrixFinPlaceDef w B := by
      ext a
      simp only [finPlaceMatrixFinPlaceDef, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply, ← mulVec_mulVec]
      exact witt_subspace_iff_of_fin_place_matrix_lem_2 hU
    show (finPlaceDef_6 n w).relIndex (finPlaceMatrixFinPlaceDef w (U * B)) = (finPlaceDef_6 n w).relIndex (finPlaceMatrixFinPlaceDef w B)
    rw [hpre]
  · let f : (Fin n → F) →+ (Fin n → F) := (Matrix.mulVecLin U).toAddMonoidHom
    have hf : Function.Surjective f := fun y =>
      ⟨U⁻¹ *ᵥ y, by simp [f, mulVec_mulVec, mul_nonsing_inv _ hunit]⟩
    have hpre : finPlaceMatrixFinPlaceDef w (B * U) = (finPlaceMatrixFinPlaceDef w B).comap f := by
      ext a
      simp [finPlaceMatrixFinPlaceDef, f, mulVec_mulVec]
    have hint : finPlaceDef_6 n w = (finPlaceDef_6 n w).comap f := by
      ext a
      simp only [AddSubgroup.mem_comap, f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
      exact (witt_subspace_iff_of_fin_place_matrix_lem_2 hU).symm
    show (finPlaceDef_6 n w).relIndex (finPlaceMatrixFinPlaceDef w (B * U)) = (finPlaceDef_6 n w).relIndex (finPlaceMatrixFinPlaceDef w B)
    rw [hpre]
    conv_lhs => rw [hint]
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hf]

end Arithmetic2.FixedDegree
