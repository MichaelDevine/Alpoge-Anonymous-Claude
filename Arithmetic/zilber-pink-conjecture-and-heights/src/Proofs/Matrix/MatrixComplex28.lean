import Proofs.Matrix.MatrixDetSubmodule52
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmodule8
import Proofs.Matrix.MatrixSubmoduleComplex15
import Proofs.Matrix.MatrixDetLinIndep8
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529
open Matrix Complex
open W hiding auxDef_9058 AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open aux_sym_10278 hiding auxDef_4023 auxDef_9209 auxDef_12462 linIndepComplexDef_14 auxDef_6280 complexDef_68
theorem aux_lem_20604 (aux_sym_3714 : aux_sym_4729.W.AuxNs525.submoduleDef_23) (hTR : aux_sym_10769) (h_step_11496 : aux_sym_8323) (hFI : auxDef_8510) (h_step_22190 : aux_sym_3402) (hBC : AuxNs5313) (hHK : AuxNs3180) : AuxNs6652 := fun D₀ y₀ t₀ c n => .up (.aux_sym_1392 (j := 892)
  ((aux_lem_23880 hTR h_step_11496 hFI h_step_22190 hBC hHK D₀ y₀ t₀ c n).imp fun _ ⟨τ, h⟩ => .intro τ (b := ⟨fun _ _ => trivial⟩) h) fun R _ s =>
  ⟨aux_sym_4729.A 892 R, le_refl (aux_sym_4729.A 892 R), .intro () (b := ⟨fun _ _ => trivial⟩) ⟨trivial, fun D ι X t a l b e B Z k f aux_sym_5270 hf i =>
    aux_sym_4729.W.AuxNs525.aux_sym_4037 aux_sym_3714 (aux_sym_4729.aux_sym_10314.aux_iff_lem_965.1 s.1.1.1) s.2.1 hBC hHK c (aux_sym_4729.aux_sym_10314.aux_lem_27691.1 s.1.2.1) (fun i => aux_sym_4729.aux_sym_10314.iff_of_matrix_lem_23.1 (s.1.2.2 i))
      D ι X t a l b e i B Z k f aux_sym_5270 hf⟩⟩)
end aux_sym_6671.aux_sym_6529
