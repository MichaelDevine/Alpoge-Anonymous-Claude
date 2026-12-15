module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

class ConvexMeasureNs2062 (L : Type*) [Lattice L] where
  val : L → ℝ
  matrix_linear_exists_of_matrix_lem_30 : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  strict : StrictMono val
  up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
  down : ∀ a : ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
export ConvexMeasureNs2062 (val)

namespace ConvexMeasureNs2062
variable {L : Type*} [Lattice L] [ConvexMeasureNs2062 L]
def rel (a b : L) : ℝ := val a - val (a ⊓ b)
def convexMeasureDef_34 (a b : L) : ℝ := val (a ⊔ b) - val (a ⊓ b)
end ConvexMeasureNs2062

class CoreArithmeticExtendNs4 (L : Type*) extends CompleteLattice L, ConvexMeasureNs2062 L where
  val_bot : val (⊥ : L) = 0
def mass_2 (L : Type*) [CoreArithmeticExtendNs4 L] : ℝ := val (⊤ : L)

class ConvexMeasureNs1242 (L : Type*) [Lattice L] extends ConvexMeasureNs2062 L where
  rank : ℝ
  shift : ℝ → L ≃o L
  shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
  polynomial_rings_lt_lem_128 : ∀ s a, val (shift s a) = val a + s * rank
  base : L
  log_card_sum_le_lem_70 : val base = 0
  prop_fld_2278 : ∀ s, 0 ≤ s → base ≤ shift s base

end PlacedTensorLiouville
