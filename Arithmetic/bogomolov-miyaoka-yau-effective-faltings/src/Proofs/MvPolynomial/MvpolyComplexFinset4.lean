import Proofs.Measure.MeasureIntermediateFieldMvpoly8
import Mathlib.RingTheory.Nullstellensatz

noncomputable section

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.Core

private def aux_sym_4098 {n : ℕ} (ξ η : AuxNs5459.AuxStruct22 n) : MvPolynomial (Fin n) ℂ :=
  open Classical in
  if h : ∃ j, η j ≠ ξ j then X h.choose - C (η h.choose) else 1

private lemma eval_ne_zero_lem_7 {n : ℕ} (ξ η : AuxNs5459.AuxStruct22 n) : eval ξ (aux_sym_4098 ξ η) ≠ 0 := by
  unfold aux_sym_4098
  split_ifs with h
  · simpa [sub_eq_zero] using (h.choose_spec).symm
  · simp

private lemma eval_eq_zero_lem_2 {n : ℕ} {ξ η : AuxNs5459.AuxStruct22 n} (aux_sym_8036 : η ≠ ξ) :
    eval η (aux_sym_4098 ξ η) = 0 := by
  have h : ∃ j, η j ≠ ξ j := Function.ne_iff.mp aux_sym_8036
  simp [aux_sym_4098, h]

theorem aux_lem_7325 : auxDef_6179 := by
  intro h_step_51424 n r Y _ U g hU hg hfin x hx
  classical
  obtain ⟨I, h_step_5657, h_step_26873⟩ := h_step_51424 n r Y U g hU hg
  set ξ := U.p x
  have hS : (U.p '' {z ∈ U.Ω | ∀ i, g i z = 0}).Finite := hfin.image _
  set s : MvPolynomial (Fin n) ℂ := ∏ η ∈ hS.toFinset, aux_sym_4098 ξ η with hs
  have h_step_38157 : eval ξ s ≠ 0 := by
    rw [hs, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun η _ => eval_ne_zero_lem_7 ξ η
  have h_step_38887 : eval ξ U.Δ ≠ 0 := hU.2.1 x hx
  have h_step_3470 : ∀ k, U.Δ * s * (MvPolynomial.X k - C (ξ k)) ∈ I.radical := by
    intro k
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro ζ hζ
    rw [mem_zeroLocus_iff] at hζ
    by_cases h_step_48166 : eval ζ U.Δ = 0
    · simp [h_step_48166]
    have hmem : ζ ∈ U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} := by
      rw [h_step_5657]
      exact ⟨h_step_48166, hζ⟩
    by_cases h_step_17646 : ζ = ξ
    · simp [h_step_17646]
    have : eval ζ s = 0 := by
      rw [hs, map_prod]
      exact Finset.prod_eq_zero (hS.mem_toFinset.mpr hmem) (eval_eq_zero_lem_2 h_step_17646)
    simp [this]
  choose m hm using fun k => (h_step_3470 k)
  set E := ∑ k, m k
  refine ⟨E, (U.Δ * s) ^ E, ?_, fun k => ?_⟩
  · rw [map_pow, map_mul]
    exact pow_ne_zero _ (mul_ne_zero h_step_38887 h_step_38157)
  · have h_step_39648 : (U.Δ * s) ^ E * (MvPolynomial.X k - C (ξ k)) ^ E ∈ I := by
      rw [← mul_pow]
      exact I.pow_mem_of_pow_mem (hm k) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    obtain ⟨a, ha, heq⟩ := h_step_26873 _ h_step_39648
    refine ⟨a, ha, fun z hz => ?_⟩
    rw [← heq z hz]
    simp

end aux_sym_5167.aux_sym_7962.Core
