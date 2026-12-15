module
public import Proofs.ArtinGalois.CurvesDefsArtinGalois1298

@[expose] public section

namespace Corollaries.Curves
open Arithmetic2.V.EffectiveForm

theorem core_arithmetic_eq_lem_15868 : IsArtinGaloisEqPred2180 := by
  intro h_eq_hyp_862 hWr h_step_hyp_488 h_step_hyp_24468 h_step_hyp_52428 h_step_hyp_38288 h_step_hyp_15000 h_step_hyp_46506 h_step_hyp_44092 InfPlacePrimeCardStruct h_step_hyp_60506 G G' h_step_hyp_58680 h_step_hyp_11990
  have hG : CoreArithmeticNs3170 G := h_step_hyp_58680.1
  have val_fld_4290 : CoreArithmeticNs3170 G^[3] := (h_step_hyp_44092 G hG).2.1 2
  have hMod := h_step_hyp_38288 h_step_hyp_44092 (h_step_hyp_488 h_eq_hyp_862 hWr) h_step_hyp_24468 G^[3] val_fld_4290 (h_step_hyp_52428 h_step_hyp_44092 G hG)
  rw [← Function.iterate_mul] at hMod
  exact h_step_hyp_46506 h_step_hyp_44092 InfPlacePrimeCardStruct h_step_hyp_60506 G G' h_step_hyp_58680 h_step_hyp_11990 hMod (h_step_hyp_15000 h_step_hyp_44092 InfPlacePrimeCardStruct G hG)

end Corollaries.Curves
