import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq9
import Proofs.General.AuxModule33

namespace AuxNs4304

open AuxNs2092.K Matrix aux_sym_5167.aux_sym_6953 MvPolynomial

open MeasureTheory

theorem aux_lem_13749 : mvpolyMatrixLinIndepDef_2 := by
  refine fun g M => (aux_lem_27335 g M).imp fun K h j l _ s hs hi => h j l s hs ?_
  rw [Fintype.linearIndependent_iff] at hi ⊢
  refine fun c hc => hi c (funext fun τ => funext fun a => ?_)
  have cont (G) : Continuous (mvpolyMatrixComplexDef_22 M τ.1 G) := (continuous_eval G).comp (continuous_pi (by
    rintro (b | b)
    exacts [continuous_const, (complex_deriv_lem_25 τ.2 b).continuous]))
  have zero (z) : ∑ G : s, c G * mvpolyMatrixComplexDef_22 M τ.1 G z = 0 := by simpa [mvpolyMatrixComplexDef_22] using congrFun hc (τ, z)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mvpolyMatrixComplexDef_47, integralComplexExpDef_2, ← integral_const_mul,
    ← mul_assoc]
  rw [← integral_finsetSum _ fun G _ => Continuous.continuousOn (by fun_prop) |>.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)]
  simp only [← Finset.sum_mul, zero, zero_mul, integral_zero, Pi.zero_apply]

end AuxNs4304
