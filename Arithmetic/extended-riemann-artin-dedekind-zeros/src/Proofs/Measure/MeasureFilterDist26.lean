module

public import Proofs.Measure.MeasureIntegrableIntegralEqZero8
public import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureIntegrableIntegral91

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

theorem aux_lem_152 : AuxNs355 (aux_sym_6440 L) := AuxNs6457.aux_lem_152

instance : AuxNs355 (aux_sym_6440 L) := aux_lem_152

theorem aux_eq_lem_15952 (x : aux_sym_6440 L) : aux_sym_226 1 x = x := AuxNs6457.aux_eq_lem_15952 x

theorem aux_eq_lem_6447 (s t : ℝ≥0) (x : aux_sym_6440 L) : aux_sym_226 (s * t) x = aux_sym_226 s (aux_sym_226 t x) :=
  AuxNs6457.aux_eq_lem_6447 s t x

theorem aux_eq_lem_4879 (x : aux_sym_6440 L) : aux_sym_226 0 x = const 0 := AuxNs6457.aux_eq_lem_4879 x

theorem dist_eq_of_nnreal_lem_5 (t : ℝ≥0) (x y : aux_sym_6440 L) : dist (aux_sym_226 t x) (aux_sym_226 t y) = t * dist x y :=
  AuxNs6457.dist_eq_of_nnreal_lem_5 t x y

theorem dist_eq_of_nnreal_lem_13 (s t : ℝ≥0) (x : aux_sym_6440 L) :
    dist (aux_sym_226 s x) (aux_sym_226 t x) = |(s:ℝ) - t| * dist x (const 0) :=
  AuxNs6457.dist_eq_of_nnreal_lem_13 s t x

instance : aux_sym_10020 (aux_sym_6440 L) where
  zero := const 0
  smul := aux_sym_226
  one_smul := aux_eq_lem_15952
  mul_smul := aux_eq_lem_6447
  zero_smul' := aux_eq_lem_4879
  aux_sym_9889 := dist_eq_of_nnreal_lem_5
  dist_nnreal_fld := dist_eq_of_nnreal_lem_13

theorem aux_eq_lem_274 : (0 : aux_sym_6440 L) = const 0 := rfl

theorem aux_eq_lem_22 (t : ℝ≥0) (x : aux_sym_6440 L) : t • x = aux_sym_226 t x := rfl

theorem aux_sym_8603 (a : ℝ) : (0 : aux_sym_6440 L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl

theorem aux_sym_10291 {t : ℝ≥0} (ht : t ≠ 0) (x : aux_sym_6440 L) (a : ℝ) : (t • x).step a = x.step (a / t) :=
  eq_of_nnreal_lem_444 ht x a

open aux_sym_10020
def aux_sym_9799 (x x' : aux_sym_6440 L) : Prop := x ⊞₂ x' = 0
def AuxNs6352 (x x' : aux_sym_6440 L) (S : L) : Prop := aux_sym_6129 (aux_sym_294 S) x + aux_sym_6129 (aux_sym_294 S) x' = 0
def AuxNs5301 (x x' z : aux_sym_6440 L) : Prop := ∀ a, AuxNs6352 x x' (z.step a)
structure AuxNs3561 {J : Type} (x x' : J → aux_sym_6440 L) : Prop where
  aux_sym_2786 : ∀ j, aux_sym_9799 (x j) (x' j)
  aux_sym_10934 : ∀ i j, AuxNs5301 (x i) (x' i) (x j) ∧ AuxNs5301 (x i) (x' i) (x' j)
end aux_sym_6440

end aux_sym_4249
