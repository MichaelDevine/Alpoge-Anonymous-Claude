import Proofs.IntermediateField.IntermediateFieldPolyMatrix34
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10271
open aux_sym_2902

theorem aux_lem_14435 (h : AuxNs5964.detNormAevalDef) : detNormDef_2 := fun D x a δ b c d => ⟨(h D x a δ b.1 c d).2.1, (h D x a δ b.1 c d).2.2.1⟩
theorem aux_lem_13495 (aux_sym_1033 : F.auxDef_6035) (aux_sym_484 : AuxNs5964.auxDef_11381) (S : aux_sym_10109) (env : aux_sym_4504.primeComplexDef S) : aux_sym_1965 S := fun D aux_sym_10991 => by
  obtain ⟨g, c, ζ, a, env⟩ := env D aux_sym_10991
  obtain ⟨c', -, aux_sym_484⟩ := aux_sym_484 D _ g aux_sym_10991
  refine ⟨c + c', ζ, a, fun p v x δ l cp z cm r x' u m => ?_⟩
  have := Fact.mk v.hp.1
  obtain ⟨e, rfl, e2⟩ := env p v (by omega) cp z
  exact (aux_sym_484 p e e2 (by omega) x δ ⟨e.cm x cm.1 (((aux_sym_1033 D).2.1 x cm.1).1 cm), r⟩ x' u m).imp fun α h => ⟨h.1, h.2.1, h.2.2.2⟩
def auxDef_5662 : Prop := E.aux_sym_8136 → AuxNs2424.auxDef_6416 → Top.auxDef_407 → (∃ S, aux_sym_1965 S) → auxDef_5437
theorem aux_lem_28741 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (s2 : aux_sym_9078.F.mvpolySubfieldComplexDef) (n1 : aux_sym_9078.F.aux_sym_10678) (tr : aux_sym_9078.F.aux_sym_10769) (aux_sym_7971 : aux_sym_9078.F.subgroupComplexDef_8) (aux_sym_5555 : aux_sym_9078.F.AuxNs452)
    (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (aux_sym_3657 : aux_sym_9078.F.aux_sym_5953) (p2 : aux_sym_9078.F.aux_sym_3199) (aux_sym_838 : aux_sym_9078.F.aux_sym_7320) (aux_sym_8279 : aux_sym_9078.F.aux_sym_9809) (aux_sym_712 : aux_sym_9078.aux_sym_7320.AuxNs1892) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_4711 : aux_sym_9078.aux_sym_6091.auxDef_2625)
    (aux_sym_5985 : aux_sym_9078.aux_sym_6091.auxDef_3853) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_9088 : F.AuxNs5361) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_1033 : F.auxDef_6035) (aux_sym_3939 : F.compactDef_3)
    (t0 : F.auxDef_4846) (re : auxDef_12687) (aux_sym_2767 : auxDef_1901) (al : auxDef_9491) (aux_sym_6407 : auxDef_13518) (sc : auxDef_10148) (aux_sym_10622 : auxDef_4396) (aux_sym_6643 : G.iUnionDef_9) (ge : G.auxDef_11478) (m0 : aux_sym_67) (pt : normDef_19)
    (t1 : AuxNs475) (t2 : aux_sym_1183) (aux_sym_9222 : aux_sym_6445) (aux_sym_8421 : aux_sym_3388) (aux_sym_9739 : AuxNs81) (aux_sym_7625 : aux_sym_9099) (aux_sym_9982 : AuxStruct23.auxDef_13616) (ho : AuxStruct23.complexContinuousNormDef_2) (aux_sym_6886 : AuxStruct23.auxDef_11677) (aux_sym_4243 : AuxStruct23.auxDef_12162)
    (sp : AuxStruct23.auxDef_12418) (aux_sym_7584 : AuxStruct23.auxDef_12220) (dg : Top.finrankDef_59) (cd : Top.auxDef_12990) (ap : AuxNs5964.detNormAevalDef) : auxDef_5662 := fun ch pl en ⟨S, fr⟩ =>
  aux_sym_5807 n1 aux_sym_7971 aux_sym_6806 p2 lv aux_sym_10622 aux_sym_9982 ho aux_sym_6886 aux_sym_4243 sp aux_sym_7584 S fun D => aux_lem_14462 n1 aux_sym_6806 p2 aux_sym_838 (aux_lem_3905 aux_sym_1524 a2 s2 n1 tr aux_sym_5555 aux_sym_6806 aux_sym_3657 p2 aux_sym_838 aux_sym_8279) lv aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_9088 aux_sym_6849
    aux_sym_1033 aux_sym_3939 t0 re aux_sym_2767 al aux_sym_6407 sc aux_sym_6643 ge m0 pt t1 t2 aux_sym_9222 aux_sym_8421 aux_sym_9739 aux_sym_7625 S
    (aux_lem_2216 en dg cd S (fun _ => aux_lem_13135 a2 aux_sym_712 f1 aux_sym_4711 aux_sym_5985 ch pl lv aux_sym_10256 (aux_lem_14435 ap) S fr) D)
theorem top (h : auxDef_5662) (aux_sym_1033 : F.auxDef_6035) (ch : E.aux_sym_8136) (pl : AuxNs2424.auxDef_6416) (en : Top.auxDef_407) (aux_sym_484 : AuxNs5964.auxDef_11381) (env : ∃ S, aux_sym_4504.primeComplexDef S) : auxDef_5437 :=
  h ch pl en (env.imp (aux_lem_13495 aux_sym_1033 aux_sym_484))
end aux_sym_6671.aux_sym_10271
