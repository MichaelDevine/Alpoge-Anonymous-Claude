import Proofs.General.AuxDefs43
import Proofs.LaurentSeries.LaurentFinrankSubmoduleEqZero
import Proofs.LaurentSeries.LaurentMatrixDetEqZero

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

open aux_sym_5167.aux_sym_7962.AuxNs3968

theorem aux_lem_27946 : auxDef_5646 := by
  intro hS O K _ _ _ _ _ _ g C hg hC hy hf
  obtain ⟨h_step_26621, aux_sym_3898⟩ := LaurentFinrankNs3.le_of_alg_hom_lem_41 hS C hg hC hy hf
  obtain ⟨Cb, h_step_8670, h_step_36186, h_step_2827⟩ :=
    (hS.aux_sym_9094 (ResidueField O) g (LaurentLocalRingNs3.aux_decl_260 C.ring)).1 h_step_26621 aux_sym_3898
  obtain ⟨C', hC', -, h_step_35653, hlift⟩ := LaurentMatrixNs3.laurent_alg_hom_eq_lem_9 hS C hg hC hy Cb h_step_8670 h_step_36186 h_step_2827
  choose y h_step_15471 hyk using hlift
  have h_step_36023 : ∀ j w, C'.c j w ∈ (algebraMap O K).range := fun j w =>
    ⟨(y j).coeff (w - j), by rw [AuxStruct209.c, ← h_step_15471]; rfl⟩
  obtain ⟨D, hD, h_step_53697, -, -⟩ :=
    (hS.aux_sym_9134 K g C' hC').2.2.2.2.2.2 O (algebraMap O K) (IsFractionRing.injective O K) h_step_36023
  refine ⟨D, hD, by rw [h_step_53697]; exact h_step_35653, ?_⟩
  have hDf : ∀ j, D.f j = y j := by
    intro j
    ext n
    apply IsFractionRing.injective O K
    have := congrArg (fun E : AuxStruct209 K g => (E.f j).coeff n) h_step_53697
    simp only [AuxStruct209.map] at this
    rw [← h_step_15471 j] at this
    simpa using this
  intro j w hw
  have := h_step_36186 j w hw
  simp only [AuxStruct209.c, AuxStruct209.map] at this ⊢
  rw [hDf j, hyk j]
  exact this

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
