module
public import Proofs.NumberField.NumberFieldPolyFinrank25
public import Proofs.Polynomial.PolyAlgHomCardLe
public import Proofs.Polynomial.PolyPrimeMultiset

public section

namespace AuxNs3019.AuxNs1893

open Polynomial

private lemma coeff_eq_of_poly_lem_4 {f g : ℤ[X]} {r : ℕ} (hf : f.Monic) (aux_sym_8921 : f.natDegree = r)
    (hg : g.Monic) (hg1 : g.natDegree = 1) (hfg : f ∣ g ^ r) :
    f = (X + C (g.coeff 0)) ^ r := by
  obtain ⟨q, hq⟩ := hfg
  have hqm : q.Monic := hf.of_mul_monic_left (hq ▸ hg.pow r)
  have h_step_8192 : q.natDegree = 0 := by
    have := congr_arg natDegree hq
    rw [hg.natDegree_pow, hf.natDegree_mul hqm, hg1, aux_sym_8921] at this
    omega
  rw [← hg.eq_X_add_C hg1, hq, eq_one_of_monic_natDegree_zero hqm h_step_8192, mul_one]

theorem aux_lem_21343 : auxDef_10769 := by
  intro G hG r hr f hf aux_sym_8921 aux_sym_5406
  obtain ⟨g, hg, hg1, hgd, hgf, hfg⟩ := aux_lem_17187 f hf (by omega)
  rw [aux_sym_8921] at hfg
  rcases hg1.eq_or_lt with h1 | h2
  · exact ⟨g.coeff 0, coeff_eq_of_poly_lem_4 hf aux_sym_8921 hg h1.symm hfg⟩
  exfalso
  have hgr : g.natDegree ≤ r := aux_sym_8921 ▸ natDegree_le_of_dvd hgf hf.ne_zero
  refine hG r g 1 hg.isPrimitive hg1 hgr hgd one_ne_zero (one_dvd _) fun i hi => ?_
  obtain ⟨y, hy⟩ := aux_sym_5406 i hi
  rw [one_mul, hg.leadingCoeff, one_mul]
  by_cases hfi : f.eval (i : ℤ) = 0
  · left
    have := eval_dvd (x := (i : ℤ)) hfg
    rw [hfi, zero_dvd_iff, eval_pow] at this
    exact pow_eq_zero_iff (by omega) |>.1 this
  · exact Or.inr (aux_lem_14726 r f g _ y hg h2 hgd aux_sym_8921 hgf hfg hy hfi)

end AuxNs3019.AuxNs1893
