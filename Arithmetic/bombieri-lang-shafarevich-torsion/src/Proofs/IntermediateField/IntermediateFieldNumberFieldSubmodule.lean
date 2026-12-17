module
public import Proofs.General.AuxDefs20
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationMem
public import Proofs.NumberField.NumberFieldFinrankSubmodule6
public import Proofs.Scheme.SchemeSheafNumberField4
public import Proofs.NumberField.NumberFieldDerivationKaehlerEq4

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal
open NumberField AuxNs4886 Module

public theorem aux_sym_4161 : AuxNs6145 := by
  intro K₀ hB hG hD hU K _ A m 𝒩 hm h H
  obtain ⟨F, _, _, ψ, hψ, aux_sym_5928, bound⟩ := hB K A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  have loc := aux_lem_32367 K (𝓞 K) ⊥ A 𝒩
  obtain ⟨B, -⟩ := AuxNs1508.aux_eq_lem_11632 _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have sub : smoothMultipliers_2 K (𝓞 K) (m.kaehlerAlgHomCoeffDef K A.auxDef_212) ⊆ 𝒩.aux_decl_480 (m.kaehlerAlgHomCoeffDef K A.auxDef_212) :=
    fun c hc z => by
      obtain ⟨O, hO, e, hR⟩ := loc z
      rw [e]
      exact aux_lem_2021 K _ _ O _ (by rw [finrank_eq_card_basis B, Fintype.card_fin]) hO fun O' h_step_27837 le =>
        hc O' h_step_27837 fun r => le (hR r)
  have ne := hG K _ F _ ψ hψ _ m aux_sym_5928
  refine ⟨hU _ K _ m _ H (K₀.aux_sym_2119 K _ F _ ψ hψ _ m aux_sym_5928) ne sub, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 K) K :=
    { carrier := 𝒩.aux_decl_480 (m.kaehlerAlgHomCoeffDef K A.auxDef_212)
      zero_mem' := fun z => by rw [map_zero, zero_smul]; exact AuxNs1097.aux_lem_26445 _
      add_mem' := fun ha hb z => by rw [map_add, add_smul]; exact AuxNs1097.aux_lem_3403 (ha z) (hb z)
      smul_mem' := fun r c hc z => by
        obtain ⟨O, -, e, hR⟩ := loc z
        have := hc z
        rw [Algebra.smul_def, map_mul, mul_smul]
        rw [e] at this ⊢
        exact AuxNs1097.aux_lem_4640 (fun _ hx _ hy => O.mul_mem hx hy) (hR r) this }
  obtain ⟨c, hc, c₀⟩ := ne
  exact hD K _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ⟨c, sub hc, c₀⟩) (bound 𝒩 h) st

end aux_sym_5167.aux_sym_6953.AuxNs4104
