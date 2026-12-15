module
public import Proofs.LinearRecurrence.AbelianHeightsNs156CoreArithmeticField
public import Proofs.PolynomialRings.CorollariesCardNatDeg
public import Proofs.WittSubspace.CorollariesDiscrDvdDeriv

public section

namespace Corollaries.AbelianHeightsNs156

open Polynomial

private lemma coeff_eq_of_nat_deg_lem_4 {f g : ℤ[X]} {r : ℕ} (hf : f.Monic) (IsPolyCoeffNatDegLePred6 : f.natDegree = r)
    (hg : g.Monic) (hg1 : g.natDegree = 1) (hfg : f ∣ g ^ r) :
    f = (X + C (g.coeff 0)) ^ r := by
  obtain ⟨q, hq⟩ := hfg
  have hqm : q.Monic := hf.of_mul_monic_left (hq ▸ hg.pow r)
  have h_step_hyp_9328 : q.natDegree = 0 := by
    have := congr_arg natDegree hq
    rw [hg.natDegree_pow, hf.natDegree_mul hqm, hg1, IsPolyCoeffNatDegLePred6] at this
    omega
  rw [← hg.eq_X_add_C hg1, hq, eq_one_of_monic_natDegree_zero hqm h_step_hyp_9328, mul_one]

theorem core_arithmetic_eq_lem_16484 : IsLinearRecurrenceEqPred180 := by
  intro G hG r hr f hf IsPolyCoeffNatDegLePred6 deriv_coeff_nat_deg_le_lem_6
  obtain ⟨g, hg, hg1, hgd, hgf, hfg⟩ := inj_eq_lem_290 f hf (by omega)
  rw [IsPolyCoeffNatDegLePred6] at hfg
  rcases hg1.eq_or_lt with h1 | h2
  · exact ⟨g.coeff 0, coeff_eq_of_nat_deg_lem_4 hf IsPolyCoeffNatDegLePred6 hg h1.symm hfg⟩
  exfalso
  have hgr : g.natDegree ≤ r := IsPolyCoeffNatDegLePred6 ▸ natDegree_le_of_dvd hgf hf.ne_zero
  refine hG r g 1 hg.isPrimitive hg1 hgr hgd one_ne_zero (one_dvd _) fun i hi => ?_
  obtain ⟨y, hy⟩ := deriv_coeff_nat_deg_le_lem_6 i hi
  rw [one_mul, hg.leadingCoeff, one_mul]
  by_cases hfi : f.eval (i : ℤ) = 0
  · left
    have := eval_dvd (x := (i : ℤ)) hfg
    rw [hfi, zero_dvd_iff, eval_pow] at this
    exact pow_eq_zero_iff (by omega) |>.1 this
  · exact Or.inr (prime_eq_lem_118 r f g _ y hg h2 hgd IsPolyCoeffNatDegLePred6 hgf hfg hy hfi)

end Corollaries.AbelianHeightsNs156
