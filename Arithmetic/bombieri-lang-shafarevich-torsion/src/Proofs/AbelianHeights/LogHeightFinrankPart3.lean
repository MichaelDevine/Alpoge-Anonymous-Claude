import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.WittSubspace.WittSubspaceNs768PolynomialRings664
import Proofs.ArtinGalois.ArtinGaloisNs2550Den
import Proofs.WittSubspace.ArtinGaloisNs3042FinPlaceAbs
set_option autoImplicit false

open Module
theorem CanonicalHeights.P.log_height_finrank_le_of_matrix_det_lem (he : CanonicalHeights.wittDef) (hk : CanonicalHeights.IsMatrixLinearExistsPred430) : CanonicalHeights.IsFinrankMatrixDetNeZeroPred := by
  intro F r D A fd hD h0 hA
  have : NumberField F := ⟨⟩
  choose y hy c c0 hc using hA
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin r) (Fin r) F, ∀ i, y i = algebraMap F CanonicalHeights.Q ∘ B i := ⟨fun i j => ⟨y i j, hy i j⟩, fun _ => rfl⟩
  have e : A = Matrix.diagonal c * B.map (algebraMap F CanonicalHeights.Q) := by
    ext i j
    rw [Matrix.diagonal_mul, hc i, hB i]
    rfl
  have matrix_linear_eq_lem_4104 : B.det ≠ 0 := fun z => h0 (by
    rw [e, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, mul_zero])
  have d : ∀ v, CanonicalHeights.CoreArithmeticNs2824 v A = CanonicalHeights.P.WittSubspaceNs768.polynomial_rings_prop_lem_664 v (B.map (algebraMap F CanonicalHeights.Q)) := fun v => by
    rw [← CanonicalHeights.P.WittSubspaceNs768.matrix_eq_of_det_lem_8 v (e ▸ h0), ← e]
    rfl
  have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have l : ∑ i, Height.logHeight (B i) + finrank ℚ F * (r * Real.log r) ≤ D * (∑ i, CanonicalHeights.ht (A i) + r * Real.log r) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (add_nonneg
      (Finset.sum_nonneg fun i _ => (hk _ _ (A i) (A i)).1) (mul_nonneg r.cast_nonneg (Real.log_natCast_nonneg r))))
    rw [mul_add, Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [(hk _ _ (A i) (A i)).2.1 (y i) ⟨c i, c0 i, hc i⟩, hB i, he (Fin r) F _ (B i), mul_div_cancel₀ _ n0.ne']
  have k := CanonicalHeights.P.WittSubspaceNs768.log_height_finrank_le_of_matrix_det_lem (algebraMap F CanonicalHeights.Q) (fun _ n _ h => CanonicalHeights.P.ArtinGaloisNs2550.combinatorics_graph_le_of_fin_place_lem_2 n h) (fun _ _ h => ArtinGaloisNs3042.fin_place_log_finite_of_inf_place_lem h) matrix_linear_eq_lem_4104
  simp only [d]
  exact ⟨fun P v core_arithmetic_eq_lem_15176 => (k.1 P v core_arithmetic_eq_lem_15176).trans l, fun φ v core_arithmetic_eq_lem_15176 => (k.2 φ v core_arithmetic_eq_lem_15176).trans l⟩
