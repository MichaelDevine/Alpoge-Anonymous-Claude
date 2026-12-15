import Proofs.CoreArithmetic.AbelianHeightsNs148CoreArithmeticNs3170

noncomputable section

namespace Arithmetic2.EffectiveForm

open V.SchemeSetting SearchHeights AbelianHeightsNs148

theorem abelian_heights_eq_lem_1688 : AbelianHeightsNs148 := by
  intro T hK artinGaloisDef_254 h_step_hyp_24530 α _ R hR
  obtain ⟨E, hE, h_le_hyp_1800⟩ := hR
  obtain ⟨f, hf, hfG⟩ := T.enum.prop_fld_2252 (core_arithmetic_eq_of_computable_lem_72 T hE) (core_arithmetic_exists_lem_692 T hK artinGaloisDef_254 h_step_hyp_24530 E)
  refine core_arithmetic_prop_lem_612 (T.val_fld_5320.any (R := fun (b : α × CoreArithmeticNs96) x => ArtinGaloisNs846 b.2 x)
    (T.val_fld_5320.comp (linear_recurrence_eq_zero_lem_32 T).1 Computable.snd Computable.snd) (Computable.snd.comp hf))
    fun a x => ?_
  obtain ⟨hI, hO, hC⟩ := hfG a
  constructor
  · intro hx
    by_contra hno
    apply hC x
    refine ⟨fun p hp h_le_hyp_6388 => ?_, fun o ho h_step_hyp_52324 => hno ⟨o, ho, h_step_hyp_52324⟩⟩
    obtain ⟨θ, hθ⟩ := linear_recurrence_eq_zero_lem_90 _ h_le_hyp_6388.2 (fun i => (p.2.1.getD i []).val x) p.2.2.2.2
    apply hI p hp (computable_eq_lem_6 θ x)
    refine ⟨h_le_hyp_6388, hθ, ?_⟩
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    exact hx ((h_le_hyp_1800 a x).2 ⟨fun j => (p.2.2.1.getD j []).val (computable_eq_lem_6 θ x) / p.2.2.2.1.val x, core_arithmetic_eq_lem_7230⟩)
  · rintro ⟨o, ho, h_step_hyp_52324⟩ hx
    exact hO o ho x ⟨h_step_hyp_52324, (h_le_hyp_1800 a x).1 hx⟩

end Arithmetic2.EffectiveForm
