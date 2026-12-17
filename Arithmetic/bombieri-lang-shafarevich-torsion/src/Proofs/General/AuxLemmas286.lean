import Proofs.General.AuxDefs2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero10

namespace aux_sym_7646.K

theorem AuxNs5715 : AuxStruct310 → AuxNs206 := by
  intro o k Ω E _ _ _ _ _ _ _ _ n r m z D y D' μ w π hz hy h_step_47251 h
  obtain ⟨m', π', p, q⟩ := AuxNs4243.aux_decl_21 o.aux_sym_7649 hz hy.tb h_step_47251
  refine ⟨m', π', p, fun O u i D₁ d un f I => ?_⟩
  obtain ⟨u', i', D₂, d', e, f', a⟩ := q O u i D₁ d f
  obtain ⟨J, b, c⟩ := a I
  have := h O u' i' D₂ d' (e ▸ un) f' J
  rw [e, show wt J i' = wt I i from b] at this
  exact (congrArg (fun x => O.valuation (x * _)) c).trans_le this

end aux_sym_7646.K
