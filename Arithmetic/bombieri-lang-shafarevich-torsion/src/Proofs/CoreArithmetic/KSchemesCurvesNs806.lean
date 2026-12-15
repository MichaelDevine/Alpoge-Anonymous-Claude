import Proofs.CoreArithmetic.KCoreArithmeticStruct478
import Proofs.PolynomialRings.PolynomialRingsNs1462AbsExists108

namespace ProjectiveVarieties.K

theorem SchemesCurvesNs806 : CoreArithmeticStruct478 → CoreArithmeticNs102 := by
  intro o k Ω E _ _ _ _ _ _ _ _ n r m z D y D' μ w π hz hy h_eq_hyp_8246 h
  obtain ⟨m', π', p, q⟩ := PolynomialRingsNs1462.ideal_exists_of_prime_lem o.matrixLinearDef_1116 hz hy.tb h_eq_hyp_8246
  refine ⟨m', π', p, fun O u i D₁ d un f I => ?_⟩
  obtain ⟨u', i', D₂, d', e, f', a⟩ := q O u i D₁ d f
  obtain ⟨J, b, c⟩ := a I
  have := h O u' i' D₂ d' (e ▸ un) f' J
  rw [e, show wt J i' = wt I i from b] at this
  exact (congrArg (fun x => O.valuation (x * _)) c).trans_le this

end ProjectiveVarieties.K
