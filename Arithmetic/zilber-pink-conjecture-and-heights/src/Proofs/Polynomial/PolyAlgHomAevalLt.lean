module
public import Proofs.Polynomial.PolyIdealLocalization

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Polynomial

private lemma lt_of_poly_lem_11 {R : Type} [CommRing R] (p : R[X]) {n : ℕ}
    (hp : p.natDegree ≤ n) : (reflect n p).degree < ↑(n + 1) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_reflect, revAt_eq_self_of_lt (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

private lemma aux_lem_2192 {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {r : K} (hr : r ≠ 0) (hmem : r ∈ Algebra.adjoin R ({r⁻¹} : Set K)) : IsIntegral R r := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hp' : aeval r⁻¹ p = r := hp
  let _ : Invertible r⁻¹ := invertibleOfNonzero (inv_ne_zero hr)
  have hrefl := eval₂_reflect_mul_pow (algebraMap R K) r⁻¹ p.natDegree p le_rfl
  rw [invOf_eq_inv, inv_inv] at hrefl
  refine ⟨X ^ (p.natDegree + 1) - reflect p.natDegree p,
    monic_X_pow_sub (lt_of_poly_lem_11 p le_rfl), ?_⟩
  have h2 : eval₂ (algebraMap R K) r (reflect p.natDegree p) * r⁻¹ ^ p.natDegree = r := by
    rw [hrefl, ← aeval_def, hp']
  have aux_sym_1515 : eval₂ (algebraMap R K) r (reflect p.natDegree p) = r ^ (p.natDegree + 1) := by
    calc eval₂ (algebraMap R K) r (reflect p.natDegree p)
        = eval₂ (algebraMap R K) r (reflect p.natDegree p) * r⁻¹ ^ p.natDegree *
            r ^ p.natDegree := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hr, one_pow, mul_one]
      _ = r ^ (p.natDegree + 1) := by rw [h2, pow_succ']
  rw [eval₂_sub, eval₂_X_pow, aux_sym_1515, sub_self]

theorem aux_lem_27521 : auxDef_9305 := by
  intro R K _ _ _ r hr hni hu
  apply hni
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  have h_step_44602 : (b : K) * r⁻¹ = 1 := congrArg Subtype.val hb
  have h_step_42392 : (b : K) = r := by
    calc (b : K) = (b : K) * r⁻¹ * r := by rw [mul_assoc, inv_mul_cancel₀ hr, mul_one]
      _ = r := by rw [h_step_44602, one_mul]
  have hmem := b.2
  rw [h_step_42392] at hmem
  exact aux_lem_2192 hr hmem

end aux_sym_5167.aux_sym_6953
