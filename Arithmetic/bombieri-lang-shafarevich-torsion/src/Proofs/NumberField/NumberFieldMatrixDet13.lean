import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.NumberField.NumberFieldPlaceValuation4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe16
import Proofs.NumberField.NumberFieldPlaceFinrank14
set_option autoImplicit false

open Module
theorem aux_sym_3085.P.aux_sym_2923 (he : aux_sym_3085.auxDef_260) (hk : aux_sym_3085.aux_sym_7685) : aux_sym_3085.matrixDetFinrankDef := by
  intro F r D A fd hD h0 hA
  have : NumberField F := ⟨⟩
  choose y hy c c0 hc using hA
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin r) (Fin r) F, ∀ i, y i = algebraMap F aux_sym_3085.Q ∘ B i := ⟨fun i j => ⟨y i j, hy i j⟩, fun _ => rfl⟩
  have e : A = Matrix.diagonal c * B.map (algebraMap F aux_sym_3085.Q) := by
    ext i j
    rw [Matrix.diagonal_mul, hc i, hB i]
    rfl
  have aux_sym_3389 : B.det ≠ 0 := fun z => h0 (by
    rw [e, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, mul_zero])
  have d : ∀ v, aux_sym_3085.aux_sym_7622 v A = aux_sym_3085.P.NumberFieldPlaceNs24.aux_sym_3724 v (B.map (algebraMap F aux_sym_3085.Q)) := fun v => by
    rw [← aux_sym_3085.P.NumberFieldPlaceNs24.matrix_eq_of_det_lem_2 v (e ▸ h0), ← e]
    rfl
  have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have l : ∑ i, Height.logHeight (B i) + finrank ℚ F * (r * Real.log r) ≤ D * (∑ i, aux_sym_3085.ht (A i) + r * Real.log r) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (add_nonneg
      (Finset.sum_nonneg fun i _ => (hk _ _ (A i) (A i)).1) (mul_nonneg r.cast_nonneg (Real.log_natCast_nonneg r))))
    rw [mul_add, Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [(hk _ _ (A i) (A i)).2.1 (y i) ⟨c i, c0 i, hc i⟩, hB i, he (Fin r) F _ (B i), mul_div_cancel₀ _ n0.ne']
  have k := aux_sym_3085.P.NumberFieldPlaceNs24.aux_sym_2923 (algebraMap F aux_sym_3085.Q) (fun _ n _ h => aux_sym_3085.P.AuxNs5604.aux_sym_3266 n h) (fun _ _ h => aux_sym_10583.place_log_lem_3 h) aux_sym_3389
  simp only [d]
  exact ⟨fun P v aux_sym_6589 => (k.1 P v aux_sym_6589).trans l, fun φ v aux_sym_6589 => (k.2 φ v aux_sym_6589).trans l⟩
