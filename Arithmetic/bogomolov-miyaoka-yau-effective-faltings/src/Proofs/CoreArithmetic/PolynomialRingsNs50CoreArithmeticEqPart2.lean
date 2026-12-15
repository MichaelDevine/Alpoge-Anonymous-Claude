import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.MatrixLinear.MatrixLinearNs236MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2110SubmoduleExists8

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

open Arithmetic2.MilnorWood.Genus

theorem core_arithmetic_eq_lem_21622 : IsArtinGaloisEqPred904 := by
  intro hS O K _ _ _ _ _ _ g C hg hC hy hf
  obtain ⟨h_step_hyp_30152, val_fld_2332⟩ := MatrixLinearNs236.matrix_linear_mem_lem_1078 hS C hg hC hy hf
  obtain ⟨Cb, h_step_hyp_9860, h_eq_hyp_6296, h_step_hyp_3260⟩ :=
    (hS.val_fld_5536 (ResidueField O) g (CoreArithmeticNs3800.core_arithmetic_le_lem_82 C.ring)).1 h_step_hyp_30152 val_fld_2332
  obtain ⟨C', hC', -, h_eq_hyp_6194, hlift⟩ := MatrixLinearNs2110.matrix_linear_eq_lem_4420 hS C hg hC hy Cb h_step_hyp_9860 h_eq_hyp_6296 h_step_hyp_3260
  choose y h_step_hyp_17542 hyk using hlift
  have h_step_hyp_40776 : ∀ j w, C'.c j w ∈ (algebraMap O K).range := fun j w =>
    ⟨(y j).coeff (w - j), by rw [CoreArithmeticNs2430.c, ← h_step_hyp_17542]; rfl⟩
  obtain ⟨D, hD, h_step_hyp_60664, -, -⟩ :=
    (hS.val_fld_5560 K g C' hC').2.2.2.2.2.2 O (algebraMap O K) (IsFractionRing.injective O K) h_step_hyp_40776
  refine ⟨D, hD, by rw [h_step_hyp_60664]; exact h_eq_hyp_6194, ?_⟩
  have hDf : ∀ j, D.f j = y j := by
    intro j
    ext n
    apply IsFractionRing.injective O K
    have := congrArg (fun E : CoreArithmeticNs2430 K g => (E.f j).coeff n) h_step_hyp_60664
    simp only [CoreArithmeticNs2430.map] at this
    rw [← h_step_hyp_17542 j] at this
    simpa using this
  intro j w hw
  have := h_eq_hyp_6296 j w hw
  simp only [CoreArithmeticNs2430.c, CoreArithmeticNs2430.map] at this ⊢
  rw [hDf j, hyk j]
  exact this

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
