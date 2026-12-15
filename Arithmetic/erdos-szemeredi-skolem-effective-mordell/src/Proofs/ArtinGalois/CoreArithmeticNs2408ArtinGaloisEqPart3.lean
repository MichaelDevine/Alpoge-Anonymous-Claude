module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.SchemesCurves.SchemesCurvesNs210SchemesCurvesMem
public import Proofs.AbelianHeights.NeronMatrixLinearEq
public import Proofs.SchemesCurves.NeronSchemesCurvesInjPart2
public import Proofs.SchemesCurves.SchemesCurvesNs888SchemesCurvesExistsPart2

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal ENNReal
open NumberField Neron Module

public theorem artin_galois_eq_lem_3752 : PolynomialRingsNs2064 := by
  intro K₀ hB hG hD hU K _ A m 𝒩 hm h H
  obtain ⟨F, _, _, ψ, hψ, polynomial_rings_iff_lem_290, bound⟩ := hB K A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  have loc := schemes_curves_eq_lem_3956 K (𝓞 K) ⊥ A 𝒩
  obtain ⟨B, -⟩ := SchemesCurvesNs210.schemes_curves_eq_lem_2838 _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have sub : smoothMultipliers K (𝓞 K) (m.primeSpectrumCoeffDef K A.SchemesCurvesStruct8) ⊆ 𝒩.convexMeasureDef_76 (m.primeSpectrumCoeffDef K A.SchemesCurvesStruct8) :=
    fun c hc z => by
      obtain ⟨O, hO, e, hR⟩ := loc z
      rw [e]
      exact schemes_curves_eq_lem_222 K _ _ O _ (by rw [finrank_eq_card_basis B, Fintype.card_fin]) hO fun O' h_eq_hyp_4800 le =>
        hc O' h_eq_hyp_4800 fun r => le (hR r)
  have ne := hG K _ F _ ψ hψ _ m polynomial_rings_iff_lem_290
  refine ⟨hU _ K _ m _ H (K₀.core_arithmetic_eq_lem_4494 K _ F _ ψ hψ _ m polynomial_rings_iff_lem_290) ne sub, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 K) K :=
    { carrier := 𝒩.convexMeasureDef_76 (m.primeSpectrumCoeffDef K A.SchemesCurvesStruct8)
      zero_mem' := fun z => by rw [map_zero, zero_smul]; exact WittSubspaceIdealsNs.matrix_linear_eq_lem_11186 _
      add_mem' := fun ha hb z => by rw [map_add, add_smul]; exact WittSubspaceIdealsNs.matrix_linear_prop_lem_244 (ha z) (hb z)
      smul_mem' := fun r c hc z => by
        obtain ⟨O, -, e, hR⟩ := loc z
        have := hc z
        rw [Algebra.smul_def, map_mul, mul_smul]
        rw [e] at this ⊢
        exact WittSubspaceIdealsNs.abelian_heights_prop_lem_114 (fun _ hx _ hy => O.mul_mem hx hy) (hR r) this }
  obtain ⟨c, hc, c₀⟩ := ne
  exact hD K _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ⟨c, sub hc, c₀⟩) (bound 𝒩 h) st

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
