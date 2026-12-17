module
public import Proofs.NumberField.NumberFieldMatrixDet47

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private theorem aux_le_lem_1106 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ aux_sym_7900 w (n : L) := by
  unfold aux_sym_7900
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

theorem eq_zero_of_number_field_lem_21 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {x y : ℕ} (hy : y ≠ 0) (h : aux_sym_7900 w ((x : L) * y) = 0) : aux_sym_7900 w (x : L) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_7900]
  · have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
    have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
    have hmul : aux_sym_7900 w ((x : L) * y) = aux_sym_7900 w (x : L) + aux_sym_7900 w (y : L) := by
      unfold aux_sym_7900
      rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
        ((Valuation.ne_zero_iff _).2 hy'), neg_add]
    rw [hmul] at h
    have := aux_le_lem_1106 w x
    have := aux_le_lem_1106 w y
    omega

end AuxNs3019.AuxNs273
