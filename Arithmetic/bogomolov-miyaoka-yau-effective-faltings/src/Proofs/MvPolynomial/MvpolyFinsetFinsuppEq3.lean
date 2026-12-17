import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs3250

theorem aeval_eq_lem_68 {L : Type} [Field L] {ι : Type} [Fintype ι] (G : MvPolynomial ι L) (e : ℕ)
    (hG : G.IsHomogeneous e) (c : L) (y : ι → L) :
    MvPolynomial.aeval (c • y) G = c ^ e * MvPolynomial.aeval y G := by
  change MvPolynomial.eval (c • y) G = c ^ e * MvPolynomial.eval y G
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hG (MvPolynomial.mem_support_iff.mp hd)
  have aux_sym_8921 : ∑ i, d i = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

end AuxNs3250

theorem AuxNs3250 : AuxStruct286 := by
  intro L K _ _ _ X y c hc
  refine ⟨fun ⟨hy, h⟩ => ⟨smul_ne_zero hc hy, fun G e hG hX => ?_⟩,
    fun r v ⟨G, H, e, hG, hH, h_step_26561, hr, aux_sym_6589⟩ => ?_⟩
  · rw [AuxNs3250.aeval_eq_lem_68 G e hG, h G e hG hX, mul_zero]
  · refine ⟨G, H, e, hG, hH, ?_, hr, ?_⟩
    · rw [AuxNs3250.aeval_eq_lem_68 H e hH]
      exact mul_ne_zero (pow_ne_zero _ hc) h_step_26561
    · rw [AuxNs3250.aeval_eq_lem_68 G e hG, AuxNs3250.aeval_eq_lem_68 H e hH, aux_sym_6589,
        mul_div_mul_left _ _ (pow_ne_zero _ hc)]

end aux_sym_5167.AuxNs4944
