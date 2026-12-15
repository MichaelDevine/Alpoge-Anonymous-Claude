module
public import Proofs.AbelianHeights.CorollariesSumMem2
public import Proofs.AbelianHeights.CorollariesAbelianHeights346

@[expose] public section

namespace Corollaries

private lemma abelian_heights_eq_lem_2836 {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.weierstrassP z = Q.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma deriv_eq_lem_778 {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.derivWeierstrassP z = Q.derivWeierstrassP z := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem deriv_sum_mem_lem_2 {L₁ L₂ L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ a * z ∈ L₂.lattice) {s : Finset ℂ} (hs : IsAbelianHeightsExistsPred136 L₁ L' s)
    (z : ℂ) :
    L₂.weierstrassP (a * z) = a⁻¹ ^ 2 *
        (L₁.weierstrassP z + ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t)) ∧
      L₂.derivWeierstrassP (a * z) =
        a⁻¹ ^ 3 * (L₁.derivWeierstrassP z + ∑ t ∈ s, L₁.derivWeierstrassP (z - t)) := by
  obtain ⟨L₀, h_lt_hyp_1648, -, -, hP⟩ := deriv_iff_lem_18 L₂ ha
  have h_step_hyp_7594 : L₀.lattice = L'.lattice := by
    ext w
    rw [h_lt_hyp_1648, hL']
  obtain ⟨h₁, h₂⟩ := hP z
  constructor
  · rw [← sum_mem_lem_390 hs z, ← abelian_heights_eq_lem_2836 h_step_hyp_7594, h₁, ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]
  · rw [← deriv_sum_mem_lem_6 hs z, ← deriv_eq_lem_778 h_step_hyp_7594, h₂,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]

end Corollaries
