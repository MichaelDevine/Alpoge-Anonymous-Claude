import Proofs.NumberField.NumberFieldPlaceMvpoly54

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField IsDedekindDomain

namespace AuxNs3177

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_10597 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    v.intValuation (x + j * y) ≤ max (v.intValuation x) (v.intValuation y) := by
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' (v.intValuation_le_one _)

theorem aux_lem_5326 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    max (v.intValuation (x + j * y)) (v.intValuation y) = max (v.intValuation x) (v.intValuation y) := by
  refine le_antisymm (max_le (aux_le_lem_10597 v j x y) (le_max_right _ _)) (max_le ?_ (le_max_right _ _))
  have h := aux_le_lem_10597 v j (x + j * y) (-y)
  rw [Valuation.map_neg] at h
  simpa using h

end AuxNs3177

open AuxNs3177 in
theorem aux_lem_9005 : AuxNs3177 := by
  intro hS F _ _ q G j x y
  have aux_sym_1515 := (hS (𝓞 F) (j : 𝓞 F) G).2.1 x y
  unfold mvpolyFinrankIdealDef_2
  simp only [aux_sym_1515, aux_lem_5326]

end aux_sym_5167.AuxNs477
