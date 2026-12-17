import Proofs.General.AuxDefs24
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix27
import Proofs.NumberField.NumberFieldFinrankEval
import Proofs.NumberField.NumberFieldAlgHomExp
import Proofs.NumberField.NumberFieldFinrankLogLe11
import Proofs.NumberField.NumberFieldLinearMapComputable
import Proofs.General.Det
import Proofs.General.AuxLemmas187
import Proofs.General.AuxLemmas146
import Proofs.Scheme.SchemeSheafLinIndepExists
set_option autoImplicit false

namespace aux_sym_3085.Poly
open aux_sym_5167.AuxNs2305.AuxNs3063

theorem aux_sym_5807 : P.NumberFieldRingHomNs.AuxNs1460 := ⟨(aux_sym_217 · 0), _, _, aux_lem_17591, fun g => ⟨aux_sym_1705 g 0,
  (((by decide : Even 8).mul_right _).mul_right _), Dvd.intro_left _ rfl,
  (Nat.add_le_add_right (Nat.le_add_left _ _) 1).trans (aux_le_lem_4890 g 0 0)⟩⟩

theorem aux_sym_4897 : aux_decl_639 where
  fld_1260 := aux_sym_5167.aux_sym_6953.Dual.aux_lem_22018
  fld_574 := aux_sym_512
  fld_319 := aux_sym_6498
  aux_sym_10184 := aux_sym_5167.AuxNs2305.AuxNs3063.aux_lem_461
  fld_814 := aux_sym_3304
  fld_1482 := aux_sym_2119
  fld_1664 := aux_sym_3497
  aux_sym_6968 := aux_sym_3599
  fld_2264 := aux_sym_5167.aux_sym_6953.Dual.aux_lem_25544
  fld_990 := aux_sym_5167.aux_sym_6953.Dual.aux_decl_629
  fld_2306 := aux_sym_9273
  fld_2879 := aux_sym_10477
  fld_2151 := aux_sym_5167.aux_sym_6953.Dual.aux_lem_2452
  fld_978 := aux_sym_5167.aux_sym_6953.AuxNs4886.aux_lem_7915
  fld_674 := aux_lem_6905
  fld_2700 := aux_sym_5167.AuxNs2305.AuxNs1936.aux_lem_6601
  aux_sym_3837 := aux_sym_9716.aux_lem_20682
  fld_211 := aux_sym_9716.aux_lem_10925
  aux_sym_6236 := aux_sym_9716.aux_lem_11634
  fld_2161 := aux_sym_9716.aux_lem_14278
  aux_sym_4231 := aux_sym_9716.aux_lem_12123
  fld_2925 := aux_sym_9716.aux_lem_17534
  aux_sym_4697 := aux_sym_5807
  fld_2699 := aux_sym_3085.P.aux_sym_6075 AuxNs3345.aux_sym_8482 aux_lem_9496 aux_lem_18156 aux_lem_14136 aux_lem_8128 aux_lem_2826

theorem aux_lem_26802 : auxDef_9592 := aux_lem_10872 (aux_sym_10276 aux_sym_4897 aux_sym_9716.aux_sym_2496)
theorem aux_lem_21685 : auxDef_5817 := aux_lem_28107 (aux_sym_10276 aux_sym_4897 aux_sym_9716.aux_sym_2496)
theorem aux_sym_10411 : AuxNs4035 := aux_lem_17576 (aux_sym_10276 aux_sym_4897 aux_sym_9716.aux_sym_2496)
theorem aux_decl_123 : linIndepDef := aux_lem_20783 (aux_sym_10276 aux_sym_4897 aux_sym_9716.aux_sym_2496)
theorem aux_sym_4681 : aux_sym_8238 := ⟨fun K _ A m c P => ⟨(aux_lem_9507 (aux_sym_10276 aux_sym_4897 aux_sym_9716.aux_sym_2496) K A m c).1 P,
  (aux_lem_9507 (aux_sym_10276 aux_sym_4897 aux_sym_9716.aux_sym_2496) K A m c).2.2 P⟩, P.aux_sym_2516 aux_sym_5167.aux_sym_6953.aux_lem_15000 aux_lem_21381⟩
theorem aux_sym_4360 : numberFieldDef_3 :=
  P.aux_decl_87 AuxNs4536.aux_sym_4681 ⟨_, ((AuxNs4536.aux_lem_19243.2 _ _).1 AuxNs4386.aux_sym_2743).2.2.1⟩

end aux_sym_3085.Poly
