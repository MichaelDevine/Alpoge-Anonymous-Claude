import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.Derivation.DerivationMvpolyMatrix25
import Proofs.Measure.MeasurableMeasureIntegralEq14

set_option autoImplicit false

theorem aux_sym_7646.B.aux_sym_4799.aux_decl_255 : aux_sym_7646.B.aux_sym_4799.AuxNs106 := by
  intro k L A _ _ _ _ _ _ σ P β j z φ w h1 h2 z0 aux_sym_6643 h Q aux_sym_9284
  obtain ⟨s, f, f1, f2⟩ := aux_sym_7646.MeasurableMeasureNs84.aux_sym_5556 h1 h2 Q
  exact (mul_eq_zero.1 ((f2 ℂ _ w aux_sym_6643).trans (h f _ f1 ((f2 L _ z z0).symm.trans (mul_eq_zero_of_left aux_sym_9284 _))))).resolve_right (pow_ne_zero _ aux_sym_6643)

theorem aux_sym_7646.B.aux_lem_13142 : aux_sym_7646.B.AlgHomStruct → aux_sym_7646.B.AuxNs188 → aux_sym_7646.B.auxDef_2917 := fun o => aux_sym_7646.B.aux_sym_4799.aux_sym_216 o.fld_2355 o.aux_sym_7306 o.aux_sym_597 o.fld_2260 o.cramer aux_sym_7646.B.aux_sym_4799.aux_decl_255
