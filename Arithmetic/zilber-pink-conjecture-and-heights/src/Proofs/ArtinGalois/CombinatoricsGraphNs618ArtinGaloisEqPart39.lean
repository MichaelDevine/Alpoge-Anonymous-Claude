module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart41
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart42
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1740
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Smul
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem artin_galois_eq_lem_8498 (p : CoreArithmeticNs226 L) {Γ₁ : Type} {W₁ : towerBound → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, towerBound → Θ α} (hV : MatrixLinearNs1134 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : ConvexMeasureConeNs14 Λ) (h_step_hyp_61160 : MatrixLinearNs370.ConvexMeasureConeNs2 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, towerBound → Γ α} (hE : ∀ α, IsConvexMeasureEqPred184 (E α) W₁) (h_lt_hyp_2190 : CombinatoricsGraphNs454 E) (s : κ → ℝ≥0) :
    (w.norm_iff_lem p).b (Λ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W fun o α => V α o)
        ((w.norm_iff_lem p).nu_2 (AnalyticZeroFree.coreArithmeticDef_1216 w.W (fun α => mvpoly_poly_eq_lem_28 (E α) (V α)) s)) ≤
      (w.norm_iff_lem p).b Λ ((w.norm_iff_lem p).nu_2 (AnalyticZeroFree.coreArithmeticDef_1216 w.W E s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  have h1 := ArtinGaloisNs1968.artin_galois_eq_lem_9054 w p hW₁ hV hVW hΛ h_step_hyp_61160 hE h_lt_hyp_2190 s
  have h2 := ArtinGaloisNs1968.artin_galois_eq_lem_3970 w p hW₁ hV hVW hΛ h_step_hyp_61160 hE h_lt_hyp_2190 s
  linarith

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
