import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V WithZero SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12 SchemesCurvesNs522
open scoped Classical

theorem val_lt_lem_156 (_h : WittSubspaceStruct286) : MatrixLinearNs2012.IsValIffPred26 := by
  intro K L _ _ _ _ Φ d S U γ κ ⟨h_det_ne_zero_hyp_26, i, j, hi, hj, e⟩
  have matrix_linear_eq_lem_4104 : 0 < U.valuation (S.B j) := by
    obtain ⟨j', h'⟩ := Function.ne_iff.1 S.val_fld_1772
    exact (zero_lt_iff.2 ((map_ne_zero _).2 h')).trans_le (hj j')
  have mem : ∀ i' j', S.A i' ≠ 0 → (κ ^ Φ.k * S.B j' / S.A i' ∈ (U : Set L) ↔
      U.valuation κ ^ Φ.k * U.valuation (S.B j') ≤ U.valuation (S.A i')) := fun i' j' a => by
    rw [SetLike.mem_coe, ← U.valuation_le_one_iff, map_div₀, map_mul, map_pow,
      div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a))]
  constructor
  · rintro ⟨i', a, h'⟩
    have := (((mem i' j a).1 (h' j)).trans (hi i')).trans_eq e
    exact (pow_le_pow_iff_left₀ zero_le zero_le Φ.pos.ne').1 (le_of_mul_le_mul_right this matrix_linear_eq_lem_4104)
  · intro le
    have a : S.A i ≠ 0 := (map_ne_zero U.valuation).1 (by
      rw [e]; exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).2 h_det_ne_zero_hyp_26)) matrix_linear_eq_lem_4104.ne')
    exact ⟨i, a, fun j' => (mem i j' a).2 (e ▸ mul_le_mul' (pow_le_pow_left₀ zero_le le _) (hj j'))⟩

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
