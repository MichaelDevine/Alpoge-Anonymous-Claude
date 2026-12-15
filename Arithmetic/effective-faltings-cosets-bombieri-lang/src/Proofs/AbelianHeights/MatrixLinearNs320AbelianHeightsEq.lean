import Proofs.AbelianHeights.MatrixLinearNs320Sum378

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open Height

namespace AbelianHeightsNs436

theorem abelian_heights_eq_lem_3012 {F τ : Type} [Field F] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F) (l : τ) :
    abelianHeightsDef_496 Λ z (Fin.cons z y) (fun _ => l) (fun _ => l) = z l := by
  classical
  unfold abelianHeightsDef_496
  erw [Matrix.det_fin_one]
  by_cases h : z l = 0 <;> simp [h]

end AbelianHeightsNs436

theorem abelian_heights_eq_lem_1606 : AbelianHeightsNs436 := by
  intro F τ _ _ _ Λ z y
  unfold logHeightDef_8
  have hz : z = (fun p : (Fin (0 + 1) → τ) × (Fin (0 + 1) → τ) => abelianHeightsDef_496 Λ z (Fin.cons z y) p.1 p.2) ∘
      fun l => ((fun _ => l), (fun _ => l)) := by
    funext l
    exact (AbelianHeightsNs436.abelian_heights_eq_lem_3012 Λ z y l).symm
  conv_lhs => rw [hz]
  exact logHeight_comp_le _ _

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
