module

public import Proofs.Measure.MeasureFilterNnrealDefs
public import Proofs.Measure.MeasurePolyPrime2
public import Proofs.Measure.MeasurePolyFilterEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime]
theorem nnreal_ne_zero_lem_2 (j : ℕ) : ((p : ℝ≥0) ^ j)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
def auxDef_3599 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) : aux_sym_10033.AuxNs66 M :=
  (aux_lem_32137 h (nnreal_ne_zero_lem_2 p j) θ (ϱ * p ^ j)).choose
def aux_sym_2433 (e : aux_sym_10033.AuxNs66 M) (m : ℤ) : M.Sub Unit := e.z.step m ⊓ e.z'.step (-m)
structure AuxNs2794 (e c : aux_sym_10033.AuxNs66 M) (cs : ℤ → aux_sym_10033.AuxNs66 M) : Prop where
  aux_sym_10934 : aux_sym_6440.AuxNs5301 e.z e.z' c.z ∧ aux_sym_6440.AuxNs5301 e.z e.z' c.z'
  eq : ∀ m t, c.z.step t ⊓ aux_sym_2433 e m = (cs m).z.step t ⊓ aux_sym_2433 e m ∧
    c.z'.step t ⊓ aux_sym_2433 e m = (cs m).z'.step t ⊓ aux_sym_2433 e m
structure AuxNs6433 (α α' β β' : M.F) : Prop where
  aux_sym_6252 : aux_sym_6440.aux_sym_9799 α α'
  aux_sym_4422 : aux_sym_6440.aux_sym_9799 β β'
  aux_sym_10934 : aux_sym_6440.AuxNs5301 α α' β ∧ aux_sym_6440.AuxNs5301 α α' β'

end aux_sym_4249.aux_sym_1256
