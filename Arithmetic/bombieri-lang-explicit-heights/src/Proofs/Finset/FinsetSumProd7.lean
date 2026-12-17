import Proofs.NumberField.NumberFieldMvpolyPoly93

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs3282
open Height

namespace AuxNs878

def aux_sym_357 {τ : Type} [DecidableEq τ] (u : τ) : τ → Fin 2 := fun t => if t = u then 0 else 1

theorem prod_eq_lem_26 {F : Type} [Field F] {τ : Type} [Fintype τ] [DecidableEq τ] (z : τ → F) (u : τ) :
    ∏ t, ![z t, 1] (aux_sym_357 u t) = z u := by
  rw [Finset.prod_eq_single u]
  · simp [aux_sym_357]
  · intro t _ ht
    simp [aux_sym_357, ht]
  · simp

end AuxNs878

open AuxNs878 in
theorem aux_lem_26033 : AuxNs878 := by
  intro F _ _ τ _ z _ _
  classical
  have hx : ∀ t, (![z t, 1] : Fin 2 → F) ≠ 0 := fun t h => by
    simpa using congrFun h 1
  have hz : z = (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ aux_sym_357 := by
    funext u
    exact (prod_eq_lem_26 z u).symm
  calc logHeight z = logHeight ((fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ aux_sym_357) := by rw [← hz]
    _ ≤ logHeight (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) := logHeight_comp_le _ _
    _ = ∑ t, logHeight ![z t, 1] := logHeight_fun_prod_eq hx

end aux_sym_5167.AuxNs409.AuxNs3282
