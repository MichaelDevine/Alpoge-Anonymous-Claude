import Proofs.Matrix.MatrixFinrankSubmoduleDefs4
import Proofs.Matrix.MatrixTraceSubmodule26
import Proofs.NumberField.NumberFieldMvpolyPoly133
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_3199
variable (S : aux_sym_10109)

def auxDef_2602 : Prop := auxDef_13449 → E.aux_sym_8136 → AuxNs2424.auxDef_6416 → auxDef_10135 → AuxNs5964.auxDef_13919 → AuxNs5964.detNormAevalDef → AuxNs5964.auxDef_5734 → AuxNs5964.auxDef_1748 → AuxNs5964.auxDef_6686 S → aux_sym_4504.auxDef_1261 S → auxDef_1261 S
def auxDef_701 : Prop := auxDef_375 → traceSubmoduleLinearMapDef_2 → auxDef_10044 → auxDef_13449 → auxDef_6416 → complexDef_162 → AuxNs2552 → auxDef_5261 → auxDef_2904 → aux_sym_2902.linearMapDef_113 → AuxNs2521.mvpolySubmoduleComplexDef_9 S → aux_sym_2639.primeDef_49 S → finrankCardDef S →
  auxDef_1551 S → aux_sym_8992 S
def auxDef_10621 : Prop := auxDef_13449 → E.aux_sym_8136 → AuxNs2424.auxDef_6416 → E.matrixLinearMapSubgroupDef → AuxNs2521.primeDef_121 → aux_sym_2639.auxDef_3853 S → E.numberFieldFinrankLogDef_52 S → E.auxDef_1748 S → aux_sym_2639.auxDef_3992 S → complexDef_162 → auxDef_1551 S →
  aux_sym_8992 S → auxDef_11570 S
def auxDef_8232 : Prop := auxDef_6416 → complexDef_162 → AuxNs2552 → auxDef_5261 → AuxNs488 → aux_sym_2902.auxDef_10222 → E.auxDef_9023 S → finrankCardDef S → aux_sym_8992 S → auxDef_11570 S → auxDef_9620 S → auxDef_12462 S

theorem aux_lem_7763 (w : auxDef_375) (r : traceSubmoduleLinearMapDef_2) (fx : auxDef_10044) (aux_sym_6360 : auxDef_13449) (pr : auxDef_12005) (lc : AuxNs488) (pl : auxDef_6416) (aux_sym_6786 : complexDef_162) (re : AuxNs2552) (sp : auxDef_5261)
    (aux_sym_5923 : auxDef_2904) (aux_sym_8463 : aux_sym_2902.auxDef_10222) (aux_sym_4629 : finrankDef_51) (aux_sym_4002 : auxDef_5492) (t1 : auxDef_10135) (en : Top.auxDef_407) (s0 : aux_sym_2902.linearMapDef_113) (ch : E.aux_sym_8136) (aux_sym_7726 : AuxNs2424.auxDef_6416)
    (aux_sym_3308 : E.matrixLinearMapSubgroupDef) (aux_sym_8675 : AuxNs2521.primeDef_121) (aux_sym_6612 : auxDef_1261 S) (ht : AuxNs2521.mvpolySubmoduleComplexDef_9 S) (rk : aux_sym_2639.primeDef_49 S) (aux_sym_5026 : aux_sym_2639.auxDef_3853 S) (aux_sym_3 : E.numberFieldFinrankLogDef_52 S)
    (go : E.auxDef_1748 S) (ce : aux_sym_2639.auxDef_3992 S) (aux_sym_4847 : E.auxDef_9023 S) (a : auxDef_12631 S) (b : auxDef_623 S) (g : auxDef_701 S) (t : auxDef_10621 S)
    (f : auxDef_3620 S) (c : auxDef_3029 S) (l : auxDef_8232 S) (e : auxDef_12343 S) : Top.auxDef_6147 S :=
  have a := a w pr aux_sym_5923 aux_sym_8463
  have b := b aux_sym_6360 aux_sym_4629 aux_sym_4002 t1 aux_sym_8463 en aux_sym_6612
  have g := g w r fx aux_sym_6360 pl aux_sym_6786 re sp aux_sym_5923 s0 ht rk a b
  have t := t aux_sym_6360 ch aux_sym_7726 aux_sym_3308 aux_sym_8675 aux_sym_5026 aux_sym_3 go ce aux_sym_6786 b g
  e aux_sym_6786 aux_sym_4847 (c pl aux_sym_6786 t) (l pl aux_sym_6786 re sp lc aux_sym_8463 aux_sym_4847 a g t (f w pl g t))

end aux_sym_6671.aux_sym_3199
