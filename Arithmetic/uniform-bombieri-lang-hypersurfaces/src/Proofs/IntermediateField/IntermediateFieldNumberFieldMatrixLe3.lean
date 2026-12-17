module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
import Proofs.Weierstrass.WeierstrassNumberFieldFinrankEq2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem finrank_le_of_intermediate_field_number_field_lem {L : Type} [Field L] [NumberField L] (E : IntermediateField ℚ L)
    {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hl : l.Prime) {x : L} (hx : x ∈ E) (h : 0 < aux_sym_7900 w x) :
    aux_sym_7900 w (l : L) ≤ finrank ℚ E * aux_sym_7900 w x := by
  let u : HeightOneSpectrum (𝓞 E) :=
    ⟨w.asIdeal.under (𝓞 E), Ideal.IsPrime.under _ _, Ideal.IsIntegral.under_ne_bot (𝓞 E) w.ne_bot⟩
  have : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have h_step_26621 (y : E) : aux_sym_7900 w (algebraMap E L y) =
      (u.asIdeal.ramificationIdx' w.asIdeal : ℤ) * aux_sym_7900 u y := by
    simp only [aux_sym_7900, ← HeightOneSpectrum.valuation_liesOver L u w y, WithZero.log_pow,
      nsmul_eq_mul, mul_neg]
  set e : ℕ := u.asIdeal.ramificationIdx' w.asIdeal
  have hx' : aux_sym_7900 w x = e * aux_sym_7900 u ⟨x, hx⟩ := h_step_26621 ⟨x, hx⟩
  have hl' : aux_sym_7900 w (l : L) = e * aux_sym_7900 u (l : E) := by rw [← h_step_26621, map_natCast]
  have hpos : 0 < aux_sym_7900 u ⟨x, hx⟩ := by
    rw [hx'] at h
    exact pos_of_mul_pos_right h (by positivity)
  have hle : aux_sym_7900 u (l : E) ≤ finrank ℚ E := by
    by_cases hlu : (l : 𝓞 E) ∈ u.asIdeal
    · exact (finrank_le_of_number_field_prime_lem u hl hlu).2
    · have h0 : aux_sym_7900 u (l : E) = 0 := by
        rw [aux_sym_7900, ← map_natCast (algebraMap (𝓞 E) E) l, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_eq_one_iff.2 hlu, WithZero.log_one, neg_zero]
      rw [h0]
      positivity
  rw [hl', hx']
  have he : (0 : ℤ) ≤ e := by positivity
  calc (e : ℤ) * aux_sym_7900 u (l : E) ≤ e * finrank ℚ E := mul_le_mul_of_nonneg_left hle he
    _ ≤ e * (finrank ℚ E * aux_sym_7900 u ⟨x, hx⟩) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hpos) he
    _ = finrank ℚ E * (e * aux_sym_7900 u ⟨x, hx⟩) := by ring

theorem intermediate_field_finrank_le_of_number_field_lem_3 {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (a b : F →+* L) (x : F) :
    ∃ E : IntermediateField ℚ L, a x ∈ E ∧ b x ∈ E ∧ finrank ℚ E ≤ finrank ℚ F ^ 2 := by
  let a' := a.toRatAlgHom
  let b' := b.toRatAlgHom
  refine ⟨a'.fieldRange ⊔ b'.fieldRange, (le_sup_left : a'.fieldRange ≤ _) ⟨x, rfl⟩,
    (le_sup_right : b'.fieldRange ≤ _) ⟨x, rfl⟩, ?_⟩
  refine (IntermediateField.finrank_sup_le _ _).trans (le_of_eq ?_)
  rw [← a'.equivFieldRange.toLinearEquiv.finrank_eq, ← b'.equivFieldRange.toLinearEquiv.finrank_eq,
    sq]

end AuxNs3019.AuxNs273
