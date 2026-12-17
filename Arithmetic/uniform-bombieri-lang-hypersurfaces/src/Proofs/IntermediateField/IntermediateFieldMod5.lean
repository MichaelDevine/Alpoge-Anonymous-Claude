import Proofs.Derivation.DerivationMvpolyLocalizationEq3
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly12
set_option autoImplicit false

namespace AuxNs5267.aux_sym_2504

theorem move : auxDef_899 := by
  intro E L σ _ aux_sym_5923 _ _ _ _ _ ψ Z D₀ n D y aux_sym_5944 cr hy
  let _ := ψ.toAlgebra
  have := aux_sym_5944.fin
  have aux_sym_1990 : IsTranscendenceBasis ℚ Z := aux_sym_5944.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, aux_sym_3336, hj⟩ := IntermediateFieldValuationNs11.aux_sym_4392 aux_sym_1990 aux_sym_5944.dual cr.tb cr.dual hy
  refine ⟨j, aux_sym_3336, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have aux_sym_8463 := IntermediateFieldValuationNs11.of_mvpoly_aeval_lem_4 cr.tb u0 ht hw
  obtain ⟨u', h_step_37429, h1, h2, pr⟩ := IntermediateFieldValuationNs11.aux_sym_357 aux_sym_1990 e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (aux_lem_16291 E σ u' aux_sym_5923.fg h_step_37429).1
  refine ⟨IntermediateFieldValuationNs11.aux_ne_zero_lem_526 aux_sym_8463 cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (IntermediateFieldValuationNs11.aux_decl_348 aux_sym_8463 hk u0 ht hw (fun N K h c hc => ?_) e h_step_37429 hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.aux_sym_939 (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

end AuxNs5267.aux_sym_2504
