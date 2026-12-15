module
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8

@[expose] public section

noncomputable section
open MeasureTheory
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem convex_measure_eq_lem_214 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] [Nonempty Θ] (Z : towerBound → Γ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    ∃ W : towerBound → Θ, MatrixLinearNs1134 (fun ω => (Z ω, W ω)) := by
  obtain ⟨W, hW, hI⟩ := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_1820 (σ := Unit) (Γ := fun _ => Γ) (fun _ => Z)
    (fun _ => IsConvexMeasureExistsPred82.1) Θ
  refine ⟨W, convex_measure_iff_lem_102.mpr ⟨IsConvexMeasureExistsPred82, hW, IsConvexMeasureExistsPred82.1, hW.1, fun c z => ?_⟩⟩
  have h := hI.2.2 (fun _ => c) z
  simp only [funext_iff, forall_const] at h
  exact h

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764

end
