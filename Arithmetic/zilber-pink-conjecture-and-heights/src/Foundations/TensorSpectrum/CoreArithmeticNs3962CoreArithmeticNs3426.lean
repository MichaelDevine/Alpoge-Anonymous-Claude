module
public import Foundations.TensorSpectrum.CoreArithmeticNs3962ArtinGalois56Part2

@[expose] public section

namespace CoreArithmeticNs3962
open Finset TensorSpectrum CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section
variable [Val]

def CoreArithmeticNs3426 : Prop := ∀ a k, k ≤ a * a → ∃ (g : Fin (2 * 4 ^ a) → BitHypercube k) (m C : ℕ),
  ∀ (J : Type) [Fintype J] (loc : J → BitHypercube k), ∃ (pos : ℕ → J → BitHypercube k) (mv : ℕ → J → Option (Fin (2 * 4 ^ a))),
    pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
    4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, #{j | pos i j = u ∧ mv i j = some p}) ^ 2 ≤
      1000 * ∑ u, #{j | loc j = u} ^ 2 + C ∧
    ∀ v, 2 ^ k * #{j | pos m j = v} ^ 2 ≤ 1000 * ∑ u, #{j | loc j = u} ^ 2 + C

end
end CoreArithmeticNs3962
