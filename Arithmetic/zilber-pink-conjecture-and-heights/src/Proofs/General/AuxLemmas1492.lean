import Proofs.Galois.GaloisIntermediateFieldNumberField56
import Proofs.Matrix.MatrixLinearMapPrime

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_2639
variable (S : aux_sym_10109)
def auxDef_12588 : Prop := Ext S → finrankSubmoduleLinearMapDef_2 → auxDef_13449 → linearMapPrimeDef → linearMapPrimeDef_3 S → primeDef_49 S
theorem aux_lem_8410 (x : Ext S) (ty : finrankSubmoduleLinearMapDef_2) (aux_sym_5344 : auxDef_3293 S) (is : auxDef_388 S) (rk : primeDef_49 S) (co : auxDef_11668) (en : auxDef_6592 S) (pa : auxDef_5666 S) (re : auxDef_1151 S)
    (a : aux_sym_3065.auxDef_997 S) (b : aux_sym_3065.auxDef_3041 S) (c : aux_sym_3065.auxDef_1808 S) (d : aux_sym_3065.auxDef_2633 S) (e : aux_sym_3065.auxDef_13633 S) (f : aux_sym_3065.auxDef_329 S) (g : aux_sym_3065.auxDef_12926 S)
    (h : aux_sym_3065.auxDef_5272 S) (i : aux_sym_3065.auxDef_6256 S) : E.auxDef_9023 S :=
  have j := aux_sym_3065.aux_decl_351 S a b c d e f g h i x rk ty
  re x ty aux_sym_5344 j.1 (pa is j.2 co en)
end aux_sym_6671.aux_sym_2639
