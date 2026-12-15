import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

theorem polynomial_rings_prop_lem_358 (hcard : CoreArithmeticNs854) (hfb : IsMvpolyPolyProdEqPred)
    (combinatoricsGraphDef_132 : PolynomialRingsNs952) (hdb : PolynomialRingsNs2318) (hln : PolynomialRingsNs1042)
    (core_arithmetic_mem_lem_832 : IsPolynomialRingsEqPred256) (hgn : PolynomialRingsNs1192) (core_arithmetic_eq_lem_22782 : PolynomialRingsNs1750) (h_step_hyp_48370 : IsPolynomialRingsEqPred1636)
    (hfe : ProdStruct16) (hfr : PolynomialRingsNs974) (h_le_hyp_13486 : PolynomialRingsNs1614) (core_arithmetic_eq_of_has_deriv_lem_2 : PolynomialRingsNs182)
    (hul : PolynomialRingsNs950) (huf : MatrixLinearNs1504) (h_step_hyp_2964 : PolynomialRingsNs1622)
    (h_step_hyp_24928 : PolynomialRingsNs724) (h_step_hyp_13926 : IsPolynomialRingsEqPred1056) (h_nat_deg_hyp_74 : PolynomialRingsNs1932) (hfp : IsPolynomialRingsEqPred1106)
    (hfd : PolynomialRingsNs672) (hfl : PolynomialRingsNs390) (hfc : MatrixLinearNs1550) : IsWittSubspaceEqPred472 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have h_closed_hyp_32 : IsPolynomialRingsPropPred28 D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, h_eq_hyp_7502⟩ := hdb hL hfb combinatoricsGraphDef_132 s r D W T θ e t g φ P 𝓛 h_closed_hyp_32
  obtain ⟨-, -, hu, core_arithmetic_eq_lem_15176, h_eq_hyp_6180, h_integral_hyp_2, hloc, hinv, IsTensorLiouvillePropPred10⟩ := hln hL s r D W T θ e t g φ P 𝓛 h_closed_hyp_32
  obtain ⟨h_step_hyp_1538, h_eq_hyp_1620⟩ := h_step_hyp_48370 s r D W T θ e t g φ P 𝓛 h_eq_hyp_7502 hu core_arithmetic_eq_lem_15176 h_eq_hyp_6180 h_integral_hyp_2 hloc hinv IsTensorLiouvillePropPred10
    (core_arithmetic_mem_lem_832 hL s r D W T θ e t g φ P 𝓛 h_closed_hyp_32) (hgn hL s r D W T θ e t g φ P 𝓛 h_closed_hyp_32)
  refine ⟨WittSubspaceNs120 s r φ, inferInstance, polynomialRingsDef_20 P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => h_step_hyp_1538 _ _ _, fun j f => h_eq_hyp_1620 _ _, core_arithmetic_eq_lem_22782 hL s r D W T θ e t g φ P 𝓛 h_closed_hyp_32⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 R c x E hE
    have h_eq_hyp_3922 := h_step_hyp_2964 hfe s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 R c x E hE
    have hu' := h_step_hyp_24928 hfe hfr h_le_hyp_13486 s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 h_eq_hyp_7502 R c x E hE
    refine ⟨polynomialRingsDef_670 P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        h_eq_hyp_3922 f j⟩⟩⟩, hu'.1, hu'.2,
      h_step_hyp_13926 hfe s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 h_eq_hyp_7502 h_step_hyp_1538 R c x E hE,
      h_nat_deg_hyp_74 hfe s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 R c x E hE,
      core_arithmetic_eq_of_has_deriv_lem_2 s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU matrix_eq_zero_lem_168 hE
    have hδ := hfd hfr h_le_hyp_13486 s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 F c z hU matrix_eq_zero_lem_168
    have h_step_hyp_32146 := hfl hfe hfr h_le_hyp_13486 hfd s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 F c z hF hU matrix_eq_zero_lem_168
    have hcol := hfc hfe hfr h_le_hyp_13486 hfd s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 F c z hF hU matrix_eq_zero_lem_168
    refine ⟨wittCoeffDef_12 z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(h_step_hyp_32146 (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (core_arithmetic_eq_of_has_deriv_lem_2 s r φ F 𝓛 c (wittCoeffDef_12 z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (h_step_hyp_32146 (j.getD 0) f).1 o
      · exact (h_step_hyp_32146 (j.getD 0) f).2.1 l
      · exact (h_step_hyp_32146 (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (h_step_hyp_32146 (j.getD 0) f).2.2.2.1 o
    · simp [artinGaloisDef_50, wittCoeffDef_12, abelianHeightsDef_36]
    · simp [coreArithmeticDef_2130, wittCoeffDef_12, abelianHeightsDef_36]

end Arithmetic2.FixedDegree
