import Proofs.NumberField.NumberFieldFinrankNorm2

namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_5167.aux_sym_10058.AuxNs263

theorem aux_lem_3680 (assemble : AuxNs3170) (le : AuxNs5250) (aux_sym_5544 : AuxNs1377) : auxDef_8580 :=
  assemble le aux_sym_5544

theorem aux_lem_9087 (assemble : AuxNs3863) (aux_sym_7760 : auxDef_13837) (summable : AuxNs3717)
    (h_step_26753 : AuxNs3717 → logFinsetSumDef_23) (sup : AuxNs3717 → AuxNs2250)
    (inf : auxDef_13837 → AuxNs3717 → AuxNs4507) (lower : AuxNs3717 → AuxNs6369) (aux_sym_5544 : AuxNs1377) :
    auxDef_14207 :=
  assemble (sup summable) (inf aux_sym_7760 summable) (lower summable) aux_sym_5544 (h_step_26753 summable)

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
