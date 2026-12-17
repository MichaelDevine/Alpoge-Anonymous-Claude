module
public import Proofs.Weierstrass.WeierstrassComplexFinsetMem
public import Proofs.Weierstrass.WeierstrassLinIndepComplex

@[expose] public section

namespace AuxNs3019

private lemma weierstrass_eq_of_complex_lem_29 {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.weierstrassP z = Q.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma eq_of_complex_lem_980 {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.derivWeierstrassP z = Q.derivWeierstrassP z := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem weierstrass_sum_eq_of_complex_lem {L₁ L₂ L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ a * z ∈ L₂.lattice) {s : Finset ℂ} (hs : complexFinsetDef_9 L₁ L' s)
    (z : ℂ) :
    L₂.weierstrassP (a * z) = a⁻¹ ^ 2 *
        (L₁.weierstrassP z + ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t)) ∧
      L₂.derivWeierstrassP (a * z) =
        a⁻¹ ^ 3 * (L₁.derivWeierstrassP z + ∑ t ∈ s, L₁.derivWeierstrassP (z - t)) := by
  obtain ⟨L₀, h_step_39855, -, -, hP⟩ := weierstrass_iff_of_complex_lem_2 L₂ ha
  have h_step_6662 : L₀.lattice = L'.lattice := by
    ext w
    rw [h_step_39855, hL']
  obtain ⟨h₁, h₂⟩ := hP z
  constructor
  · rw [← weierstrass_sum_mem_of_complex_lem hs z, ← weierstrass_eq_of_complex_lem_29 h_step_6662, h₁, ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]
  · rw [← sum_eq_of_complex_lem_24 hs z, ← eq_of_complex_lem_980 h_step_6662, h₂,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]

end AuxNs3019
