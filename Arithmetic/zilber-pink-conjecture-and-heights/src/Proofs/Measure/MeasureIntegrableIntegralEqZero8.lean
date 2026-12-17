module

public import Proofs.Measure.MeasureIntegrableIntegral97
import Proofs.Measure.MeasurableMeasureIntegralEq37
import Proofs.Measure.MeasurableMeasureIntegrableLe26

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]
theorem aux_eq_zero_lem_1930 (x : aux_sym_6440 L) : integralDef_9 x x = 0 := AuxNs2919.aux_eq_zero_lem_1930 x
theorem aux_eq_lem_6534 (x y : aux_sym_6440 L) : integralDef_9 x y = integralDef_9 y x := by
  simp only [integralDef_9, add_comm]
theorem aux_le_lem_1051 (x y z : aux_sym_6440 L) : integralDef_9 x z ≤ integralDef_9 x y + integralDef_9 y z :=
  AuxNs2919.aux_le_lem_1051 x y z
theorem aux_eq_lem_15769 {x y : aux_sym_6440 L} (h : integralDef_9 x y = 0) : x = y := AuxNs2919.aux_eq_lem_15769 h
instance : MetricSpace (aux_sym_6440 L) where
  dist := integralDef_9
  dist_self := aux_eq_zero_lem_1930
  dist_comm := aux_eq_lem_6534
  dist_triangle := aux_le_lem_1051
  eq_of_dist_eq_zero := aux_eq_lem_15769
theorem integral_dist_eq_lem_3 (x y : aux_sym_6440 L) :
    dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (aux_sym_3447 x y r + aux_sym_3447 y x r)) := rfl
theorem aux_sym_4449 (x y : aux_sym_6440 L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂aux_decl_825 x y := integral_eq_lem_76 x y
theorem integral_le_lem_29 (x y : aux_sym_6440 L) : Integrable (fun a => AuxStruct315.aux_decl_247 (x.step a) (y.step a)) ∧
    ∫ a, AuxStruct315.aux_decl_247 (x.step a) (y.step a) ≤ √(aux_sym_127 L) * dist x y :=
  ⟨AuxNs2919.integrable_lem_56 x y, AuxNs2919.integral_le_lem_29 x y⟩
theorem aux_lt_lem_152 (x : aux_sym_6440 L) {ε : ℝ} (hε : 0 < ε) : ∃ y : aux_sym_6440 L,
    (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε :=
  AuxNs2919.aux_lt_lem_152 x hε
theorem aux_lem_30340 : Dense {x : aux_sym_6440 L | (Set.range x.step).Finite} := by
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨y, hy, -, hxy⟩ := aux_lt_lem_152 x hε
  exact ⟨y, Metric.mem_ball'.2 hxy, hy⟩
theorem aux_lem_277 : CompleteSpace (aux_sym_6440 L) :=
  Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun _ => by positivity) fun u hu => by
      obtain ⟨y, hy⟩ := AuxNs2919.tendsto_nhds_exists_lem_15 u hu
      exact ⟨y, tendsto_iff_dist_tendsto_zero.2 hy⟩
theorem tendsto_nhds_exists_lem_2 {x : ℕ → aux_sym_6440 L} {y : aux_sym_6440 L} (h : Tendsto x atTop (𝓝 y)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => AuxStruct315.aux_decl_247 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  AuxNs2919.tendsto_nhds_exists_lem_2 (tendsto_iff_dist_tendsto_zero.1 h)
end aux_sym_6440

end aux_sym_4249
