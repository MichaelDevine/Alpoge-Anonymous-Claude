import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64 (coreArithmeticDef_22)

namespace CombinatoricsGraphFieldNs6

section Field
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem combinatorics_graph_eq_of_inj_lem_14 {k : ℕ} {c : Fin (k + 2) → ℤ} (hc : Function.Injective fun i => (c i : K))
    (z : Fin (k + 2) → M.F) (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) (s : ℤ) :
    IsConvexMeasureExistsPred82 p c z s = z 0 ⊞₂ z 1 := by
  classical
  have convexMeasureDef_462 : ∀ i, (if h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) then z h.choose else 0) =
      z i := fun i => by
    have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
    simp only [dite_eq_left h]
    rw [hc (OnePoint.coe_injective h.choose_spec)]
  have ne : ((c 0 : K) : OnePoint K) ≠ ((c 1 : K) : OnePoint K) := fun e => by
    have := hc (OnePoint.coe_injective e)
    simp at this
  unfold IsConvexMeasureExistsPred82
  rw [convex_measure_eq_lem_1262 (N := {((c 0 : K) : OnePoint K), ((c 1 : K) : OnePoint K)}) p]
  · refine Eq.trans ?_ (congrArg₂ (· ⊞₂ ·) (convexMeasureDef_462 0) (convexMeasureDef_462 1))
    convert inj_eq_lem_210 p _ _ ne
  · intro v core_arithmetic_eq_lem_15176
    rcases Finset.mem_insert.1 core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.1 core_arithmetic_eq_lem_15176]
      exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
  · intro v core_arithmetic_eq_lem_15176 hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
    rw [convexMeasureDef_462]
    refine hz i ?_
    by_contra hi
    have : i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases this with rfl | rfl <;> simp at hn
end Field

end CombinatoricsGraphFieldNs6

open CombinatoricsGraphFieldNs6 in
theorem combinatorics_graph_eq_lem_996 : CombinatoricsGraphFieldNs6 := by
  intro p _ _ V k z r σ hk hz
  have hc := ConvexMeasureNs64.inj_eq_lem_146 (AlgebraicClosure (ZMod p)) p hk
  let z' : Fin (k + 2) → V.M.F := fun v => if 2 ≤ (v : ℕ) then 0 else z v
  have two : IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 _) z' σ = z 0 ⊞₂ z 1 := by
    rw [combinatorics_graph_eq_of_inj_lem_14 p hc z' (fun v core_arithmetic_eq_lem_15176 => ite_eq_left_iff.2 fun h => absurd core_arithmetic_eq_lem_15176 h) σ]
    simp [z']
  rw [← two]
  refine (sum_le_lem_792 p hc z z' σ).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have log_eventually_lem_8 : ∀ i : Fin k, dist (z i.succ.succ) (z' i.succ.succ) ≤ r := fun i => by
    simp only [z', Fin.val_succ, le_add_iff_nonneg_left, zero_le, ite_true]
    exact hz _ (by simp)
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => log_eventually_lem_8 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  simp only [z', Fin.val_zero, Fin.val_succ]
  simp only [show ¬ 2 ≤ 0 from by omega, show ¬ 2 ≤ 0 + 1 from by omega, ite_false, dist_self, zero_add]
  exact sum

end Arithmetic2.E.CoreArithmeticNs3914
