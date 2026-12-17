import Proofs.General.AuxLemmas935
import Proofs.Scheme.SchemeIdealLocalRing4
import Proofs.Scheme.SchemeLocalRingRingHom2
import Proofs.NumberField.NumberFieldPolyAlgHomLe
import Proofs.NumberField.NumberFieldNormLog3
import Proofs.Kaehler.KaehlerDetFinrankEq
import Proofs.NumberField.NumberFieldMvpolyAlgHom20
import Proofs.Scheme.SchemeNumberFieldMvpoly4
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEq3
import Proofs.Submodule.SubmoduleLinIndepIdealEq
import Proofs.Scheme.SchemeSheafFinrank
import Proofs.Scheme.SchemeSheafSubmoduleEq
import Proofs.NumberField.NumberFieldPolyAlgHom4
import Proofs.Scheme.SchemeLocalRingAlgHom2
import Proofs.General.AlgHom13
import Proofs.Scheme.SchemeSheafNumberField11
import Proofs.NumberField.NumberFieldPlaceFinrankEq19
import Proofs.IntermediateField.IntermediateFieldNumberField5

namespace aux_sym_5167.AuxNs416
open aux_sym_5167.V.aux_sym_956 AuxNs4790

theorem aux_sym_2898 : auxDef_8338 :=
  aux_decl_72.atlas aux_sym_6007.aux_sym_2013 aux_decl_72.aux_sym_9165 aux_decl_72.aux_sym_8086 (aux_decl_72.fld_770 aux_decl_72.aux_sym_8086)

theorem aux_decl_147 : auxDef_13547 := aux_decl_72.dualBasis aux_decl_72.rank aux_sym_6007.basis aux_sym_6007.dual

theorem aux_sym_4466 : numberFieldNormDef_3 := aux_decl_72.aux_sym_4466 aux_decl_72.aux_sym_7738

theorem aux_sym_1692 : numberFieldNormLogDef_2 := aux_decl_72.aux_sym_1692 aux_decl_72.aux_sym_7738 aux_sym_4466 aux_decl_72.fld_992

theorem aux_lem_6855 : numberFieldNormLogDef_3 := aux_lem_18333 aux_decl_72.aux_sym_7738 aux_sym_4466 aux_lem_19335 aux_lem_7603

theorem aux_lem_15391 : AuxNs6167 := aux_lem_4095 aux_sym_2898 aux_lem_6855

theorem aux_lem_27457 : auxDef_14268 :=
  aux_lem_26205 aux_decl_72.aux_sym_9165 aux_decl_72.aux_sym_8086 (aux_decl_72.fld_770 aux_decl_72.aux_sym_8086) aux_decl_72.rank aux_sym_6007.wedge

theorem aux_decl_968 : numberFieldLogDef_13 :=
  aux_lem_22107 aux_decl_72.aux_sym_7738 aux_sym_2898 aux_decl_147 aux_sym_4466 aux_sym_1692 aux_decl_72.fld_1008 _ aux_decl_435.2.2.2

theorem aux_lem_5057 : numberFieldFinrankNormDef_5 := aux_lem_18452 aux_decl_72.aux_sym_7738 aux_sym_2898 aux_decl_147
  aux_sym_4466 aux_sym_1692 aux_decl_72.fld_1008 _ aux_decl_435.2.2.2

theorem iff_of_number_field_lem_5 {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} (A : V.AuxNs84) :
    A.AuxNs6264 ↔ ∃ m σ, A.auxDef_3255 m σ :=
  have dim := aux_decl_72.fld_2603 aux_decl_72.fld_2786 aux_decl_72.fld_2310
  ⟨aux_decl_72.fld_1193 dim aux_sym_2898 aux_decl_147 aux_decl_72.centre k V A,
    fun ⟨m, σ, h⟩ => aux_lem_18347 dim aux_sym_2898 aux_decl_147 aux_decl_72.centre k V A m σ h⟩

theorem aux_lem_16201 : numberFieldDef_103 :=
  aux_lem_8357 aux_decl_72.aux_sym_8086 aux_sym_2898 aux_decl_147 fun _ _ _ _ A m σ h => (iff_of_number_field_lem_5 A).2 ⟨m, σ, h⟩

theorem aux_lem_6303 : sheafDef_24 := aux_lem_29626 aux_lem_27779

theorem aux_lem_16846 : numberFieldFinrankFinsetDef_19 → sheafNumberFieldFinrankDef_2 :=
  aux_lem_20065 aux_decl_72.aux_sym_7738 aux_lem_15391 (aux_decl_72.fld_689 aux_decl_72.aux_sym_7738) aux_lem_27457 aux_decl_968
    aux_lem_5057 aux_decl_72.fld_1008 aux_decl_72.rank aux_lem_6303 aux_lem_16201 aux_lem_8581
    aux_lem_2601 (aux_lem_3415 aux_decl_72.aux_sym_7738 aux_lem_660 aux_lem_15391 aux_lem_16201
      aux_decl_968 aux_lem_5057 aux_decl_72.fld_1008)

theorem aux_lem_21688 (h : numberFieldFinrankFinsetDef_19) : aux_sym_4157.auxDef_2601 :=
  aux_lem_11604 (aux_lem_16846 h)

theorem aux_lem_4716 (G : ℕ → ℕ) (h : auxDef_6118 G) : aux_sym_4157.auxDef_2601 :=
  aux_lem_21688 ((aux_decl_72.fld_398 aux_decl_72.aux_sym_7738 aux_sym_2898 (fun _ _ _ _ A => (iff_of_number_field_lem_5 A).1) aux_decl_147
    aux_decl_72.rank aux_sym_6007.evaluation aux_sym_4466 aux_sym_1692 aux_decl_72.fld_1008 _ aux_decl_435.2.2.2 G).1 h)

theorem aux_decl_1020 : ∃ (K D A : (auxDef_13438 matrixDef_191).AuxNs84)
    (h_step_55577 aux_sym_7133 aux_sym_966 : (auxDef_13438 matrixDef_191).AuxNs5602), K.AuxNs3658 ∧ D.algHomDef_115 ∧ A.AuxNs6264 ∧
      D.aux_decl_382 = (schemeSheafDef_31.support : Set aux_sym_3157) ∧ K.numberFieldNormLogDef_8 h_step_55577 ∧ D.numberFieldNormLogDef_8 aux_sym_7133 ∧
        A.numberFieldNormLogDef_8 aux_sym_966 := by
  obtain ⟨K, hK⟩ := (aux_lem_27457 ℚ (auxDef_13438 matrixDef_191)).2
  obtain ⟨D, -, hD, supp⟩ := aux_lem_6303 ℚ (auxDef_13438 matrixDef_191) _ intermediate_field_number_field_ne_zero_lem.1
  obtain ⟨A, -, hA⟩ := aux_lem_16201 ℚ matrixDef_191
  obtain ⟨h_step_55577, wK⟩ := aux_lem_15391 ℚ _ K
  obtain ⟨aux_sym_7133, aux_sym_1715⟩ := aux_lem_15391 ℚ _ D
  obtain ⟨aux_sym_966, h_step_20475⟩ := aux_lem_15391 ℚ _ A
  exact ⟨K, D, A, h_step_55577, aux_sym_7133, aux_sym_966, hK, hD, hA, supp, wK, aux_sym_1715, h_step_20475⟩

end aux_sym_5167.AuxNs416
