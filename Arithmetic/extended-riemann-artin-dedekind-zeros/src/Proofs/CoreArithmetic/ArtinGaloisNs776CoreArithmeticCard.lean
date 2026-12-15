module

public import Proofs.ArtinGalois.ArtinGaloisNs776Spec
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem core_arithmetic_prop_of_card_lem_34 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : MatrixLinearNs1134 Z' := by
  choose g hg using IsConvexMeasureExistsPred82.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact ConvexMeasureNs878.convex_measure_prop_of_bij_lem_18 IsConvexMeasureExistsPred82 ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776

end
