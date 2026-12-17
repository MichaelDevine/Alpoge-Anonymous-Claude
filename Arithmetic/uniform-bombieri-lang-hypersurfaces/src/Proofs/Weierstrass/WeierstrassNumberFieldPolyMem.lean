module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly6

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {L L' : PeriodPair} {s : Finset ℂ}

private lemma aux_sym_7215 (hs : complexFinsetDef_9 L L' s) {t : ℂ} (ht : t ∈ s) :
    ∃ u ∈ s, -t - u ∈ L.lattice := by
  rcases hs.2.2.2 (-t) (neg_mem (hs.2.1 t ht).1) with h | h
  · exact absurd (by simpa using neg_mem h) (hs.2.1 t ht).2
  · exact h

private lemma weierstrass_eq_of_complex_lem_27 {t u : ℂ} (h : -t - u ∈ L.lattice) :
    L.weierstrassP u = L.weierstrassP t ∧ L.derivWeierstrassP u = -L.derivWeierstrassP t := by
  have e : u = -t - (-t - u) := by ring
  constructor
  · calc L.weierstrassP u = L.weierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.weierstrassP (-t) := L.weierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = L.weierstrassP t := L.weierstrassP_neg t
  · calc L.derivWeierstrassP u = L.derivWeierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.derivWeierstrassP (-t) := L.derivWeierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = -L.derivWeierstrassP t := L.derivWeierstrassP_neg t

private lemma weierstrass_sum_eq_zero_of_complex_lem (hs : complexFinsetDef_9 L L' s) (x : ℂ) :
    ∑ t ∈ s, L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2) = 0 := by
  have hodd : ∀ t u : ℂ, -t - u ∈ L.lattice →
      L.derivWeierstrassP u / (2 * (x - L.weierstrassP u) ^ 2) =
        -(L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2)) := by
    intro t u h
    obtain ⟨h₁, h₂⟩ := weierstrass_eq_of_complex_lem_27 h
    rw [h₁, h₂, neg_div]
  refine Finset.sum_involution (fun t ht ↦ (aux_sym_7215 hs ht).choose) ?_ ?_ ?_ ?_
  · intro t ht
    rw [hodd t _ (aux_sym_7215 hs ht).choose_spec.2, add_neg_cancel]
  · intro t ht aux_sym_8036 heq
    have h := hodd t _ (aux_sym_7215 hs ht).choose_spec.2
    rw [heq] at h
    exact aux_sym_8036 (by linear_combination h / 2)
  · intro t ht
    exact (aux_sym_7215 hs ht).choose_spec.1
  · intro t ht
    have hu := (aux_sym_7215 hs ht).choose_spec
    have aux_sym_6589 := (aux_sym_7215 hs hu.1).choose_spec
    refine hs.2.2.1 _ aux_sym_6589.1 t ht ?_
    have e : (aux_sym_7215 hs hu.1).choose - t =
        (-(aux_sym_7215 hs ht).choose - t) -
          (-(aux_sym_7215 hs ht).choose - (aux_sym_7215 hs hu.1).choose) := by
      ring
    rw [e]
    refine L.lattice.sub_mem ?_ aux_sym_6589.2
    convert hu.2 using 1
    ring

theorem weierstrass_eq_of_complex_lem_19 (hs : complexFinsetDef_9 L L' s)
    {z : ℂ} (hz : z ∉ L.lattice) (aux_sym_8036 : ∀ t ∈ s, L.weierstrassP z ≠ L.weierstrassP t) :
    L'.weierstrassP z = finsetSumDef_123 L.weierstrassP
      (fun t ↦ (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2)
      (fun t ↦ (12 * L.weierstrassP t ^ 2 - L.g₂) / 4) s (L.weierstrassP z) := by
  have h_step_12338 : ∀ t ∈ s, L.weierstrassP (z - t) - L.weierstrassP t =
      ((4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2 /
          (L.weierstrassP z - L.weierstrassP t) ^ 2 +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / 4 / (L.weierstrassP z - L.weierstrassP t)) +
      L.derivWeierstrassP z *
        (L.derivWeierstrassP t / (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2)) := by
    intro t ht
    have h := sub_ne_zero.mpr (aux_sym_8036 t ht)
    rw [weierstrass_of_complex_lem_3 L hz (hs.2.1 t ht).2 (aux_sym_8036 t ht)]
    field_simp
  rw [weierstrass_sum_mem_of_complex_lem hs, finsetSumDef_123, Finset.sum_congr rfl h_step_12338, Finset.sum_add_distrib,
    ← Finset.mul_sum, weierstrass_sum_eq_zero_of_complex_lem hs, mul_zero, add_zero]

end AuxNs3019.AuxNs273
