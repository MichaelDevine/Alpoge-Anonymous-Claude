module

public import Proofs.Measure.MeasureFilterDistLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

class aux_sym_10020 (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  aux_sym_9889 : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y
  dist_nnreal_fld : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a:ℝ) - b| * dist x 0

namespace aux_sym_10020
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X]
def aux_sym_2804 (x : X) : ℝ := dist x 0
def aux_sym_6129 (x y : X) : ℝ := (aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 - dist x y ^ 2) / 2
variable [AuxNs355 X]
def box (x y : X) : X := (2 : ℝ≥0) • AuxNs355.mid x y
scoped infixl:65 " ⊞₂ " => box
structure AuxNs938 (K : Set X) : Prop where
  zero : (0 : X) ∈ K
  smul : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  box : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K
  add : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, aux_sym_6129 z (x ⊞₂ y) = aux_sym_6129 z x + aux_sym_6129 z y
def aux_sym_5591 (n n' z : X) : Prop := aux_sym_6129 z n + aux_sym_6129 z n' = 0
def aux_sym_5842 (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => aux_sym_5842 x n ⊞₂ x n
end aux_sym_10020

end aux_sym_4249
