import Proofs.MvPolynomial.MvpolyMatrixFinrank39
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq35

set_option autoImplicit false
namespace aux_sym_2832.C

theorem aux_sym_55 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (aux_sym_8407 : aux_sym_10729) (good : auxDef_1748) (aux_sym_9404 : aux_sym_7922) (aux_sym_4629 : auxDef_2911) (gc : aux_sym_5553) :
    aux_sym_2685 ∧ auxDef_11148 ∧ aux_sym_5538 ∧ auxDef_229 ∧ auxDef_8166 ∧ auxDef_4329 ∧ auxDef_9635 ∧ schemeFinrankDef ∧ auxDef_3002 :=
  have aux_sym_7125 := aux_lem_2724 G l k aux_sym_8407 aux_sym_9404 aux_sym_4629 gc
  have aux_sym_5615 := aux_lem_17975 G l k aux_sym_8407 aux_sym_9404 aux_sym_7125
  have cl := aux_lem_4905 G l k aux_sym_8407 aux_sym_9404 aux_sym_7125 aux_sym_5615
  have aux_sym_10135 := aux_lem_12390 G l k aux_sym_8407 aux_sym_9404 aux_sym_5615
  ⟨aux_sym_7125, aux_sym_5615, cl, aux_lem_15969 G l aux_sym_9404 cl, aux_lem_31368 G l aux_sym_8407 good aux_sym_9404 cl, aux_lem_7137 l aux_sym_8407 aux_sym_9404, aux_sym_10135,
    aux_lem_19771 G l aux_sym_8407 good aux_sym_9404 aux_sym_4629 gc aux_sym_5615 cl aux_sym_10135, aux_lem_30023 G l aux_sym_8407 good aux_sym_9404 gc cl⟩

end aux_sym_2832.C
