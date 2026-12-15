import Proofs.AbelianHeights.AbelianHeightsNs284AbelianHeights194

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
open Height

namespace AbelianHeightsNs64

def IsCoreArithmeticExistsPred22 {τ : Type} [DecidableEq τ] (u : τ) : τ → Fin 2 := fun t => if t = u then 0 else 1

theorem prod_eq_lem_108 {F : Type} [Field F] {τ : Type} [Fintype τ] [DecidableEq τ] (z : τ → F) (u : τ) :
    ∏ t, ![z t, 1] (IsCoreArithmeticExistsPred22 u t) = z u := by
  rw [Finset.prod_eq_single u]
  · simp [IsCoreArithmeticExistsPred22]
  · intro t _ ht
    simp [IsCoreArithmeticExistsPred22, ht]
  · simp

end AbelianHeightsNs64

open AbelianHeightsNs64 in
theorem abelian_heights_ne_zero_lem_298 : AbelianHeightsNs64 := by
  intro F _ _ τ _ z _ _
  classical
  have hx : ∀ t, (![z t, 1] : Fin 2 → F) ≠ 0 := fun t h => by
    simpa using congrFun h 1
  have hz : z = (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ IsCoreArithmeticExistsPred22 := by
    funext u
    exact (prod_eq_lem_108 z u).symm
  calc logHeight z = logHeight ((fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) ∘ IsCoreArithmeticExistsPred22) := by rw [← hz]
    _ ≤ logHeight (fun I : τ → Fin 2 => ∏ t, ![z t, 1] (I t)) := logHeight_comp_le _ _
    _ = ∑ t, logHeight ![z t, 1] := logHeight_fun_prod_eq hx

end Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
