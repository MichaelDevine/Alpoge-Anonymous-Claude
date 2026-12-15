module
public import Proofs.AbelianHeights.ConvexMeasureNs62DerivEq246

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {L L' : PeriodPair} {s : Finset ℂ}

private lemma abelian_heights_exists_lem_128 (hs : IsAbelianHeightsExistsPred136 L L' s) {t : ℂ} (ht : t ∈ s) :
    ∃ u ∈ s, -t - u ∈ L.lattice := by
  rcases hs.2.2.2 (-t) (neg_mem (hs.2.1 t ht).1) with h | h
  · exact absurd (by simpa using neg_mem h) (hs.2.1 t ht).2
  · exact h

private lemma deriv_eq_lem_758 {t u : ℂ} (h : -t - u ∈ L.lattice) :
    L.weierstrassP u = L.weierstrassP t ∧ L.derivWeierstrassP u = -L.derivWeierstrassP t := by
  have e : u = -t - (-t - u) := by ring
  constructor
  · calc L.weierstrassP u = L.weierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.weierstrassP (-t) := L.weierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = L.weierstrassP t := L.weierstrassP_neg t
  · calc L.derivWeierstrassP u = L.derivWeierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.derivWeierstrassP (-t) := L.derivWeierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = -L.derivWeierstrassP t := L.derivWeierstrassP_neg t

private lemma deriv_sum_eq_zero_lem_14 (hs : IsAbelianHeightsExistsPred136 L L' s) (x : ℂ) :
    ∑ t ∈ s, L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2) = 0 := by
  have hodd : ∀ t u : ℂ, -t - u ∈ L.lattice →
      L.derivWeierstrassP u / (2 * (x - L.weierstrassP u) ^ 2) =
        -(L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2)) := by
    intro t u h
    obtain ⟨h₁, h₂⟩ := deriv_eq_lem_758 h
    rw [h₁, h₂, neg_div]
  refine Finset.sum_involution (fun t ht ↦ (abelian_heights_exists_lem_128 hs ht).choose) ?_ ?_ ?_ ?_
  · intro t ht
    rw [hodd t _ (abelian_heights_exists_lem_128 hs ht).choose_spec.2, add_neg_cancel]
  · intro t ht coeff_ne_zero_of_val_lem heq
    have h := hodd t _ (abelian_heights_exists_lem_128 hs ht).choose_spec.2
    rw [heq] at h
    exact coeff_ne_zero_of_val_lem (by linear_combination h / 2)
  · intro t ht
    exact (abelian_heights_exists_lem_128 hs ht).choose_spec.1
  · intro t ht
    have hu := (abelian_heights_exists_lem_128 hs ht).choose_spec
    have core_arithmetic_eq_lem_15176 := (abelian_heights_exists_lem_128 hs hu.1).choose_spec
    refine hs.2.2.1 _ core_arithmetic_eq_lem_15176.1 t ht ?_
    have e : (abelian_heights_exists_lem_128 hs hu.1).choose - t =
        (-(abelian_heights_exists_lem_128 hs ht).choose - t) -
          (-(abelian_heights_exists_lem_128 hs ht).choose - (abelian_heights_exists_lem_128 hs hu.1).choose) := by
      ring
    rw [e]
    refine L.lattice.sub_mem ?_ core_arithmetic_eq_lem_15176.2
    convert hu.2 using 1
    ring

theorem abelian_heights_eq_lem_1594 (hs : IsAbelianHeightsExistsPred136 L L' s)
    {z : ℂ} (hz : z ∉ L.lattice) (coeff_ne_zero_of_val_lem : ∀ t ∈ s, L.weierstrassP z ≠ L.weierstrassP t) :
    L'.weierstrassP z = sumDef_532 L.weierstrassP
      (fun t ↦ (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2)
      (fun t ↦ (12 * L.weierstrassP t ^ 2 - L.g₂) / 4) s (L.weierstrassP z) := by
  have h_abs_hyp_36 : ∀ t ∈ s, L.weierstrassP (z - t) - L.weierstrassP t =
      ((4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2 /
          (L.weierstrassP z - L.weierstrassP t) ^ 2 +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / 4 / (L.weierstrassP z - L.weierstrassP t)) +
      L.derivWeierstrassP z *
        (L.derivWeierstrassP t / (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2)) := by
    intro t ht
    have h := sub_ne_zero.mpr (coeff_ne_zero_of_val_lem t ht)
    rw [deriv_eq_lem_246 L hz (hs.2.1 t ht).2 (coeff_ne_zero_of_val_lem t ht)]
    field_simp
  rw [sum_mem_lem_390 hs, sumDef_532, Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_add_distrib,
    ← Finset.mul_sum, deriv_sum_eq_zero_lem_14 hs, mul_zero, add_zero]

end Corollaries.ConvexMeasureNs62
