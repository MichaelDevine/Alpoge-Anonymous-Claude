import Proofs.NumberField.NumberFieldMvpolyMatrix101

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open Height

namespace AuxNs5056

theorem aux_lem_30938 {F τ : Type} [Field F] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F) (l : τ) :
    matrixDef_211 Λ z (Fin.cons z y) (fun _ => l) (fun _ => l) = z l := by
  classical
  unfold matrixDef_211
  erw [Matrix.det_fin_one]
  by_cases h : z l = 0 <;> simp [h]

end AuxNs5056

theorem aux_lem_16311 : AuxNs5056 := by
  intro F τ _ _ _ Λ z y
  unfold auxDef_12036
  have hz : z = (fun p : (Fin (0 + 1) → τ) × (Fin (0 + 1) → τ) => matrixDef_211 Λ z (Fin.cons z y) p.1 p.2) ∘
      fun l => ((fun _ => l), (fun _ => l)) := by
    funext l
    exact (AuxNs5056.aux_lem_30938 Λ z y l).symm
  conv_lhs => rw [hz]
  exact logHeight_comp_le _ _

end aux_sym_5167.AuxNs409.AuxNs952
