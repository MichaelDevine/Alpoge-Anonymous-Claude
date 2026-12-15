module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure ArtinGaloisStruct158 (w : CombinatoricsGraphNs232 L) (c c₂ cF : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α))
    (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) where
  sc₂ : CoreArithmeticNs3364
  inner : IsArtinGaloisLePred184 w sc sc₂ g c₂ cF
  lv : ArtinGaloisStruct322 w c sc sc₂ g σ iA artinGaloisDef_970 S q J X V Ps
  ctx : ∀ p ∈ Ps, ArtinGaloisNs1510 w c₂ cF sc₂ (coreArithmeticDef_1476 g sc.T) sc.T σ p κ
  prop_fld_1434 : ∀ p (hp : p ∈ Ps), (ctx p hp).iA = iA
  prop_fld_1346 : ∀ p (hp : p ∈ Ps), (ctx p hp).Γ = coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T)
  prop_fld_76 : ∀ p (hp : p ∈ Ps), (ctx p hp).IsArtinGaloisPropPred120 (absDef_88 (Ps := Ps) g sc.T sc.n q) (absDef_386 g σ sc.n iA artinGaloisDef_970 S)

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
