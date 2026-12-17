module

public import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Measure.MeasureTendstoNhds13

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]
theorem aux_lem_8969 (x y : aux_sym_6440 L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) :=
  AuxNs2919.aux_lem_8969 x y
def aux_decl_825 (x y : aux_sym_6440 L) : Measure (ℝ × ℝ) := (aux_lem_8969 x y).choose
def aux_decl_3 (x : aux_sym_6440 L) : Measure ℝ := (aux_decl_825 x x).map Prod.fst
def aux_sym_181 (x : aux_sym_6440 L) : ℝ := ∫ a, a ∂x.aux_decl_3
def integralDef_6 (deg : L → ℝ) (x : aux_sym_6440 L) : ℝ :=
  (∫ a in Set.Ioi (0:ℝ), deg (x.step a)) + ∫ a in Set.Iic (0:ℝ), (deg (x.step a) - deg ⊤)
end aux_sym_6440
def aux_sym_6440.aux_sym_2728 {L : Type*} [aux_sym_7861 L] (y : aux_sym_6440 L) : aux_sym_6440 L := y.aux_sym_366 (-y.aux_sym_181)

end aux_sym_4249
