import Proofs.General.AuxDefs15
import Proofs.NumberField.NumberFieldPlaceMvpoly12
import Proofs.General.AuxDefs11

namespace aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.aux_sym_8946

theorem aux_sym_10940 (aux_sym_8186 : auxDef_8382) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : aux_sym_217 a i b ≤ aux_sym_217 a j b :=
  ((aux_sym_8186 a).2.2 _ (aux_sym_8186 a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem aux_lem_28080 (s : One.AuxStruct37) (span : aux_sym_280.wittPrimeDef_11) (bounded : AuxNs3435) (aux_sym_8186 : auxDef_8382)
    (aux : wittMvpolyPrimeDef_41) (h_step_53515 : AuxNs4966) (tensor : AuxNs4217)
    (point : ∀ a, AuxNs5983 (aux_sym_217 a 4) (numberFieldMvpolyFinsetDef_5 a)) (formula : ∀ a, AuxNs5983 (aux_sym_217 a 7) (numberFieldPlaceFinrankDef_51 a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : mvpolyCardSumDef a (aux_sym_217 a i) :=
  One.aux_lem_3046 s span bounded aux_sym_8186 aux h_step_53515 tensor (point a _ (aux_sym_10940 aux_sym_8186 a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (aux_sym_10940 aux_sym_8186 a hi)

structure AuxStruct110 : Prop where
  aux_sym_7738 : AuxNs3273 numberFieldPlaceFinrankDef_6
  aux_sym_2185 : AuxNs3273 mvpolyOptionAevalDef_15
  quot : auxDef_6488
  gradient : auxDef_4948
  aux_sym_4531 : auxDef_632
  aux_sym_10294 : auxDef_5984
  point : auxDef_4708
  aux_sym_5639 : auxDef_13379
  field : auxDef_1286
  dual : auxDef_3692
  aux_sym_4057 : auxDef_11810

theorem aux_lem_32394 (s : AuxStruct194) (t : AuxStruct110) (zeros : AuxNs333.mvpolyAevalDef_2) (dual : auxDef_12438)
    (ext : AuxNs5957.intermediateFieldDerivationDef_13) (sum : AuxNs6103.AuxNs5265) (count : AuxNs6103.numberFieldFinrankAevalDef_3)
    (frames : auxDef_10475) : auxDef_3398 ∧ mvpolyOptionAevalDef_19 :=
  ⟨t.aux_sym_4057 dual ext _ _ (t.dual s.aux_sym_8186 sum count t.aux_sym_2185 s.kernel s.parameters t.point t.aux_sym_5639 t.field t.quot frames),
    t.aux_sym_10294 s.aux_sym_8186 t.aux_sym_7738 t.quot t.gradient (t.aux_sym_4531 zeros) frames⟩

end aux_sym_5167.V.AuxNs391
