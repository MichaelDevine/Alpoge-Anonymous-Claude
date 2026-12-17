import Proofs.Measure.MeasurableMeasureIntegral13
import Proofs.Measure.MeasurableMatrixComplexDefs

open MvPolynomial

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_7033 : AuxStruct47 → ringHomComplexAnalyticDef → auxDef_9499 := fun o pa σ J J' _ p U G G' P aux_sym_3836 ⟨b⟩ => by
  have pa := pa σ J J' p U G G' P aux_sym_3836
  obtain ⟨d, A, h1, h2⟩ := AuxNs674.aux_decl_21 (n := σ.r * σ.n) G' U (fun β q => eval q.1 ((P q.2).h β)) b (fun β x t ht => (pa t ht x β).1.continuousAt)
    (fun β x t ht a ha h => (((pa t ht x β).2.1 a ha).1).trans_ne (mul_ne_zero (pow_ne_zero _ ha) h))
    (fun t ht x hx a ha => (((o.AuxNs3458 _ _ (G' t) x).2.2.2.2 _ (aux_sym_3836.top.form t ht) hx).2 a ha).1) fun t ht x hx => by
      obtain ⟨Ω, D, O, l, L, Q, g, a, b, c, e⟩ := o.aux_sym_5471 _ _ _ _ _ _ J' U G' aux_sym_3836.top t ht x hx
      obtain ⟨β, hβ⟩ := ((aux_sym_3836.patch t ht).aux_sym_8060 ℂ (RingHom.id ℂ) x ((o.AuxNs3458 _ _ (G' t) x).1.2 hx)).1
      exact ⟨⟨Ω, D, O, l, L, Q, β, g, c⟩, a, b, e, hβ⟩
  exact ⟨fun i => (d i).Q, fun i => (d i).β, A, fun i => ⟨(h1 i).1, ⟨_, _, _, _, _, (d i).aux_sym_8744, (d i).sub, (h1 i).2.1⟩, (h1 i).2.2⟩, h2⟩

end aux_sym_7646.aux_sym_8701
