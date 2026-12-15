module
public import Proofs.ArtinGalois.CurvesCardStruct24
public import Proofs.ArtinGalois.CurvesMvpolyPolyMatrix
public import Proofs.CombinatoricsGraph.CurvesValuesLogLe1130
public import Proofs.MatrixLinear.CurvesBallFinPlace18

@[expose] public section

noncomputable section
namespace Corollaries.Curves

private theorem core_arithmetic_eq_lem_6304 : IsCoreArithmeticEqPred216 := by
  intro h_step_hyp_1570 h_step_hyp_28856 h_step_hyp_62800 hV _ G G' h_step_hyp_58680 h_step_hyp_11990 F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  obtain ⟨S, hcard, h_eq_hyp_9522, hint⟩ :=
    h_step_hyp_28856 hV (h_step_hyp_1570 hV) G G' h_step_hyp_58680 h_step_hyp_11990 F K 𝓑 P₀ y g H q hS hPl hN
  refine ⟨S, hcard, h_eq_hyp_9522, fun w L hw h_eq_hyp_4264 hL e he D β hD => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hint w hw h_eq_hyp_4264
  exact h_step_hyp_62800 F K 𝓑 y H q P z w L hPl hN hE hw hL h1 h2 h3 h4 e he D β hD

theorem core_arithmetic_eq_lem_7612 : IsArtinGaloisEqPred42 :=
  core_arithmetic_eq_lem_6304 artin_galois_eq_lem_2484 combinatorics_graph_eq_lem_5608
    matrix_linear_mem_lem_590

end Corollaries.Curves
