module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

class AuxStruct315 (L : Type*) [Lattice L] where
  val : L → ℝ
  aux_sym_4634 : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  strict : StrictMono val
  up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
  down : ∀ a : ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
export AuxStruct315 (val)

namespace AuxStruct315
variable {L : Type*} [Lattice L] [AuxStruct315 L]
def rel (a b : L) : ℝ := val a - val (a ⊓ b)
def aux_decl_247 (a b : L) : ℝ := val (a ⊔ b) - val (a ⊓ b)
end AuxStruct315

class aux_sym_7861 (L : Type*) extends CompleteLattice L, AuxStruct315 L where
  val_bot : val (⊥ : L) = 0
def aux_sym_127 (L : Type*) [aux_sym_7861 L] : ℝ := val (⊤ : L)

class AuxNs3889 (L : Type*) [Lattice L] extends AuxStruct315 L where
  rank : ℝ
  shift : ℝ → L ≃o L
  shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
  aux_sym_5165 : ∀ s a, val (shift s a) = val a + s * rank
  base : L
  aux_sym_9225 : val base = 0
  fld_2838 : ∀ s, 0 ≤ s → base ≤ shift s base

end aux_sym_4249
