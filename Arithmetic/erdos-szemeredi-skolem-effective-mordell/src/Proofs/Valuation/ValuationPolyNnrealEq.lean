module
public import Proofs.Valuation.ValuationMvpolyPoly2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs2721
open Polynomial
open scoped NNReal

private theorem poly_eq_of_valuation_nnreal_lem {L : Type} [Field L] (w : Valuation L ℝ≥0) {q : L[X]}
    (hq : ∀ i, w (q.coeff i) ≤ 1) : ∃ Q : w.integer[X], Q.map w.integer.subtype = q := by
  have h : q ∈ lifts w.integer.subtype := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨q.coeff n, hq n⟩, rfl⟩
  exact (mem_lifts q).1 h

theorem aux_lem_12223 : auxDef_1927 := by
  intro L _ _ w q e ρ hm hq he h_step_12378 hρ hd
  obtain ⟨z, hzr, hz⟩ : ∃ z ∈ q.roots, w (e - z) < 1 := by
    by_contra! h
    have h1 : 1 ≤ w (q.eval e) := by
      rw [(IsAlgClosed.splits q).eval_eq_prod_roots_of_monic hm, map_multiset_prod, Multiset.map_map]
      exact Multiset.one_le_prod_of_one_le fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
        exact h a ha
    exact absurd (h1.trans h_step_12378) (not_le.mpr hρ)
  have hzI : w z ≤ 1 := by simpa using w.map_sub_le he hz.le
  obtain ⟨Q, rfl⟩ := poly_eq_of_valuation_nnreal_lem w hq
  obtain ⟨E, rfl⟩ : ∃ E : w.integer, (E : L) = e := ⟨⟨e, he⟩, rfl⟩
  obtain ⟨Z, rfl⟩ : ∃ Z : w.integer, (Z : L) = z := ⟨⟨z, hzI⟩, rfl⟩
  have aux_sym_398 : ∀ (P : w.integer[X]) (x : w.integer),
      (P.map w.integer.subtype).eval (x : L) = ((P.eval x : w.integer) : L) := fun P x => by
    rw [eval_map]; exact eval₂_at_apply (p := P) _ x
  have aux_sym_5944 : Q.eval Z = 0 := Subtype.ext ((aux_sym_398 Q Z).symm.trans (isRoot_of_mem_roots hzr).eq_zero)
  obtain ⟨aux_sym_10910, rfl⟩ : ∃ aux_sym_10910, Q = (X - C Z) * aux_sym_10910 := ⟨_, (mul_divByMonic_eq_iff_isRoot.2 aux_sym_5944).symm⟩
  obtain ⟨t, ht⟩ := sub_dvd_eval_sub E Z aux_sym_10910
  have hD : derivative ((X - C Z) * aux_sym_10910) = aux_sym_10910 + (X - C Z) * derivative aux_sym_10910 := by
    simp [derivative_mul]
  have hs : ∀ s : w.integer, w (((E : L) - Z) * s) < 1 := fun s => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (show w (s : L) ≤ 1 from s.2)) hz
  have h1 : eval E (aux_sym_10910 + (X - C Z) * derivative aux_sym_10910) = eval E aux_sym_10910 + (E - Z) * eval E (derivative aux_sym_10910) := by
    simp
  rw [derivative_map, aux_sym_398, hD, h1] at hd
  push_cast at hd
  have hRE : w ((eval E aux_sym_10910 : w.integer) : L) = 1 := by
    rw [← hd]
    refine w.map_eq_of_sub_lt ?_
    rw [hd, show ∀ a b : L, a - (a + b) = -b from fun a b => by ring, Valuation.map_neg]
    exact hs _
  have h_step_42381 : w ((eval Z aux_sym_10910 : w.integer) : L) = 1 := by
    rw [← hRE]
    refine w.map_eq_of_sub_lt ?_
    have h2 : ((eval Z aux_sym_10910 : w.integer) : L) - ((eval E aux_sym_10910 : w.integer) : L) = -(((E : L) - Z) * t) := by
      have h3 := congrArg (fun x : w.integer => (x : L)) ht
      push_cast at h3
      linear_combination -h3
    rw [h2, Valuation.map_neg, hRE]
    exact hs _
  refine ⟨Z, isRoot_of_mem_roots hzr, ?_, ?_⟩
  · have h2 : eval E ((X - C Z) * aux_sym_10910) = (E - Z) * eval E aux_sym_10910 := by simp
    rw [aux_sym_398, h2] at h_step_12378
    push_cast at h_step_12378
    rwa [map_mul, hRE, mul_one] at h_step_12378
  · have h3 : eval Z (aux_sym_10910 + (X - C Z) * derivative aux_sym_10910) = eval Z aux_sym_10910 := by simp
    rw [derivative_map, aux_sym_398, hD, h3]
    exact h_step_42381

end aux_sym_5167.aux_sym_6953.Dual.AuxNs2721
