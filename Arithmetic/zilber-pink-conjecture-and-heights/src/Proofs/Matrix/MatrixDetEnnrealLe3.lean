module
public import Proofs.Galois.GaloisNumberFieldMatrixDefs2
public import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field.MatrixDetNs50
open aux_sym_4249

theorem le_of_matrix_det_lem_25 {A : aux_sym_279} {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : Nat.Primes)
    {t : Matrix ι ι ℤ} (ht : (aux_sym_9362 ℚ t).det ≠ 0) {X Y : A.M.Sub ι} (hXY : X ≤ Y)
    (hX : aux_sym_279.aux_sym_4418 t X = X) (hY : aux_sym_279.aux_sym_4418 t Y = Y) : A.matrixEnnrealNnrealDef_2 ℓ t X ≤ A.matrixEnnrealNnrealDef_2 ℓ t Y := by
  have hu : IsUnit (aux_sym_9362 ℚ t).det := isUnit_iff_ne_zero.mpr ht
  have h1 : aux_sym_9362 ℚ t * (aux_sym_9362 ℚ t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2 : (aux_sym_9362 ℚ t)⁻¹ * aux_sym_9362 ℚ t = 1 := Matrix.nonsing_inv_mul _ hu
  have hX' : X.map (aux_sym_9362 ℚ t) = X := hX
  have hY' : Y.map (aux_sym_9362 ℚ t) = Y := hY
  have hc : X.aux_sym_254 (aux_sym_9362 ℚ t) = X := by
    have e : X.map (aux_sym_9362 ℚ t) = X.aux_sym_254 (aux_sym_9362 ℚ t)⁻¹ := AuxStruct26.Sub.eq_of_matrix_lem_882 h1 h2 X
    calc X.aux_sym_254 (aux_sym_9362 ℚ t) = (X.aux_sym_254 (aux_sym_9362 ℚ t)⁻¹).aux_sym_254 (aux_sym_9362 ℚ t) := by rw [← e, hX']
      _ = X.aux_sym_254 ((aux_sym_9362 ℚ t)⁻¹ * aux_sym_9362 ℚ t) := AuxStruct26.Sub.aux_eq_lem_255 _ _ _
      _ = X := by rw [h2, AuxStruct26.Sub.aux_lem_27450]
  have hb : A.aux_sym_2528 ℓ X = A.aux_sym_2528 ℓ Y ⊓ (A.aux_sym_2528 ℓ X).aux_sym_254 t := by
    have h := A.aux_sym_4424 ℓ t Y X
    rwa [hc, inf_eq_right.mpr hXY] at h
  have hm : (A.aux_sym_2528 ℓ X).map t = (A.aux_sym_2528 ℓ Y).map t ⊓ A.aux_sym_2528 ℓ X := by
    conv_lhs => rw [hb]
    exact AuxStruct26.Sub.eq_of_matrix_lem_378 _ _ _
  unfold aux_sym_279.matrixEnnrealNnrealDef_2
  rw [hX', hY', hm]
  calc (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ X) ((A.aux_sym_2528 ℓ Y).map t ⊓ A.aux_sym_2528 ℓ X)
      = (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ X) ((A.aux_sym_2528 ℓ Y).map t) :=
        AuxNs2399.aux_eq_lem_146 _ (by rw [inf_comm _ (A.aux_sym_2528 ℓ X), ← inf_assoc, inf_idem])
    _ ≤ (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ Y) ((A.aux_sym_2528 ℓ Y).map t) :=
        AuxNs2399.aux_le_lem_5168 _ ((A.aux_sym_2528 ℓ).mono hXY) _

end aux_sym_9833.Field.MatrixDetNs50
