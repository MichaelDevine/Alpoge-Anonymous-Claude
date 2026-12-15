import Proofs.PolynomialRings.MilnorWoodComp
import Mathlib.RingTheory.Nullstellensatz

noncomputable section

open MvPolynomial

namespace Arithmetic2.MilnorWood.Core

private def IsMvpolyPolyExistsPred114 {n : ℕ} (ξ η : Hyperbolic.Space2 n) : MvPolynomial (Fin n) ℂ :=
  open Classical in
  if h : ∃ j, η j ≠ ξ j then X h.choose - C (η h.choose) else 1

private lemma polynomial_rings_ne_zero_lem_84 {n : ℕ} (ξ η : Hyperbolic.Space2 n) : eval ξ (IsMvpolyPolyExistsPred114 ξ η) ≠ 0 := by
  unfold IsMvpolyPolyExistsPred114
  split_ifs with h
  · simpa [sub_eq_zero] using (h.choose_spec).symm
  · simp

private lemma polynomial_rings_eq_zero_lem_72 {n : ℕ} {ξ η : Hyperbolic.Space2 n} (coeff_ne_zero_of_val_lem : η ≠ ξ) :
    eval η (IsMvpolyPolyExistsPred114 ξ η) = 0 := by
  have h : ∃ j, η j ≠ ξ j := Function.ne_iff.mp coeff_ne_zero_of_val_lem
  simp [IsMvpolyPolyExistsPred114, h]

theorem polynomial_rings_eq_lem_1556 : IsPolynomialRingsEqPred678 := by
  intro h_step_hyp_58122 n r Y _ U g hU hg hfin x hx
  classical
  obtain ⟨I, h_step_hyp_6472, h_mem_hyp_2074⟩ := h_step_hyp_58122 n r Y U g hU hg
  set ξ := U.p x
  have hS : (U.p '' {z ∈ U.Ω | ∀ i, g i z = 0}).Finite := hfin.image _
  set s : MvPolynomial (Fin n) ℂ := ∏ η ∈ hS.toFinset, IsMvpolyPolyExistsPred114 ξ η with hs
  have h_ne_zero_hyp_1376 : eval ξ s ≠ 0 := by
    rw [hs, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun η _ => polynomial_rings_ne_zero_lem_84 ξ η
  have h_ne_zero_hyp_1400 : eval ξ U.Δ ≠ 0 := hU.2.1 x hx
  have h_integral_hyp_2 : ∀ k, U.Δ * s * (MvPolynomial.X k - C (ξ k)) ∈ I.radical := by
    intro k
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro ζ hζ
    rw [mem_zeroLocus_iff] at hζ
    by_cases h_step_hyp_54396 : eval ζ U.Δ = 0
    · simp [h_step_hyp_54396]
    have hmem : ζ ∈ U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} := by
      rw [h_step_hyp_6472]
      exact ⟨h_step_hyp_54396, hζ⟩
    by_cases h_step_hyp_19946 : ζ = ξ
    · simp [h_step_hyp_19946]
    have : eval ζ s = 0 := by
      rw [hs, map_prod]
      exact Finset.prod_eq_zero (hS.mem_toFinset.mpr hmem) (polynomial_rings_eq_zero_lem_72 h_step_hyp_19946)
    simp [this]
  choose m hm using fun k => (h_integral_hyp_2 k)
  set E := ∑ k, m k
  refine ⟨E, (U.Δ * s) ^ E, ?_, fun k => ?_⟩
  · rw [map_pow, map_mul]
    exact pow_ne_zero _ (mul_ne_zero h_ne_zero_hyp_1400 h_ne_zero_hyp_1376)
  · have h_step_hyp_44910 : (U.Δ * s) ^ E * (MvPolynomial.X k - C (ξ k)) ^ E ∈ I := by
      rw [← mul_pow]
      exact I.pow_mem_of_pow_mem (hm k) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    obtain ⟨a, ha, heq⟩ := h_mem_hyp_2074 _ h_step_hyp_44910
    refine ⟨a, ha, fun z hz => ?_⟩
    rw [← heq z hz]
    simp

end Arithmetic2.MilnorWood.Core
