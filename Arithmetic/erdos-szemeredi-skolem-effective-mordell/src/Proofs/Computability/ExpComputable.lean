import Proofs.Computability.Computable73
import Proofs.NumberField.NumberFieldExpComputable
import Proofs.General.AuxLemmas987
import Proofs.NumberField.NumberFieldPlaceFinrankEq28
import Proofs.NumberField.NumberFieldMod31
import Proofs.NumberField.NumberFieldPlaceIdealIff2
import Proofs.NumberField.NumberFieldFinset4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe43

namespace aux_sym_5167.AuxNs191.AuxNs380

noncomputable abbrev auxDef_11848 := auxDef_1348 auxDef_5959 aux_decl_475 (aux_decl_637 aux_decl_688) (aux_decl_465 aux_decl_475)
  (fun _ _ d => d) aux_decl_523 auxDef_6108

noncomputable abbrev auxDef_6059 := aux_decl_823 aux_decl_1021 aux_decl_475 (aux_decl_637 aux_decl_688)
  (aux_decl_465 aux_decl_475) aux_decl_523

theorem aux_lem_25409 : auxDef_8820 (auxDef_7697 auxDef_11848) := aux_lem_9843 aux_lem_4359
theorem aux_lem_23467 : auxDef_11375 := aux_lem_7026 aux_lem_4359
theorem aux_lem_20598 : computableDef := aux_lem_27145 aux_lem_32725

theorem aux_lem_7299 : auxDef_6362 (auxDef_7920 auxDef_11848) := aux_lem_30012 aux_lem_4359
theorem aux_lem_6315 : auxDef_12133 := aux_lem_29276 aux_lem_4359
theorem aux_lem_27370 : computableDef_39 := aux_lem_21405 aux_lem_32725

theorem aux_lem_12015 : auxDef_7042 (auxDef_8256 (auxDef_7697 auxDef_11848)) := aux_lem_26488 aux_lem_4359
theorem aux_lem_7186 : auxDef_7905 := aux_lem_3711 aux_lem_4359
theorem aux_lem_22307 : computableDef_172 := aux_lem_28743 aux_lem_32725

theorem aux_lem_10247 : auxDef_8405 (auxDef_7442 (aux_decl_815 auxDef_6059)) :=
  aux_lem_5459 aux_lem_26306 aux_lem_18694 aux_lem_22813
theorem aux_lem_32237 : auxDef_4506 :=
  aux_lem_24296 aux_lem_26306 aux_lem_18694 aux_lem_22813
theorem aux_lem_30540 : computableDef_184 :=
  aux_lem_12987 aux_lem_33494 aux_lem_18694 aux_lem_22813

theorem aux_lem_17815 : auxDef_11225 (auxDef_8955 (aux_decl_815 auxDef_6059)) :=
  aux_lem_31135 aux_lem_26306 aux_lem_13708
    aux_lem_12412
theorem aux_lem_9940 : auxDef_1965 :=
  aux_lem_16186 aux_lem_26306 aux_lem_13708
    aux_lem_12412
theorem aux_lem_779 : computableDef_158 :=
  aux_lem_1402 aux_lem_33494 aux_lem_13708
    aux_lem_12412

theorem exp_lem_46 (n t : ℕ) (hn : 2 ≤ n) :
    AuxNs3019.finsetSumProdDef_9 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (aux_decl_815 auxDef_6059 n 1 t)) :=
  exp_lem_29 aux_lem_26306 aux_lem_13708
    aux_lem_12412 n t hn

theorem aux_lem_31332 : auxDef_13679 (auxDef_10265 (aux_decl_815 auxDef_6059) auxDef_4992) :=
  aux_lem_31923 aux_lem_26306
theorem aux_lem_30003 : auxDef_7952 := aux_lem_25519 aux_lem_26306
theorem aux_lem_14638 : computableDef_64 := aux_lem_3121 aux_lem_33494

theorem aux_lem_22221 : auxDef_14126 (auxDef_460 (aux_decl_815 auxDef_6059)) :=
  aux_lem_20951 aux_lem_26306
theorem aux_lem_1199 : auxDef_5912 := aux_lem_14846 aux_lem_26306
theorem aux_lem_14889 : computableDef_90 := aux_lem_9837 aux_lem_33494

theorem aux_lem_19024 : auxDef_13448 auxDef_9329 := aux_lem_8146
theorem aux_lem_1091 : auxDef_909 := fun n d => ⟨_, aux_lem_8146 n d⟩
theorem aux_lem_8820 : computableDef_118 :=
  ⟨fun p => auxDef_9329 p.1 p.2,
    (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
        Computable.snd)).of_eq fun p => by simp only [auxDef_9329]; ring,
    aux_lem_8146⟩

theorem aux_lem_17820 : numberFieldDef_201 := aux_lem_24079 aux_lem_32237

theorem aux_lem_7408 : numberFieldPlaceFinrankDef_97 (auxDef_7442 (aux_decl_815 auxDef_6059)) :=
  aux_lem_19295 _ aux_lem_10247

theorem aux_lem_5091 : primeDef_182 (auxDef_6646 (auxDef_8955 (aux_decl_815 auxDef_6059))) :=
  aux_lem_13873 _ aux_lem_17815

theorem aux_lem_31499 : primeDef_25 := aux_lem_7084 aux_lem_779

theorem aux_lem_9711 : numberFieldMvpolyMatrixDef_17 := aux_lem_5724 aux_lem_32237

end aux_sym_5167.AuxNs191.AuxNs380
