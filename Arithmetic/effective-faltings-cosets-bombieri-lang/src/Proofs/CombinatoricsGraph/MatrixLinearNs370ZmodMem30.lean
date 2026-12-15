module

public import Proofs.ConvexMeasure.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

private theorem zmod_mem_lem_30 (v : OnePoint (ZMod p)) : Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem p v) = v :=
  Function.leftInverse_invFun (linear_recurrence_le_lem p).injective v
theorem combinatorics_graph_mem_of_zmod_lem {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p), P (Function.invFun (linear_recurrence_le_lem p) w) := fun w hw => by
  obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := Finset.mem_map.1 hw
  rw [zmod_mem_lem_30]
  exact h v core_arithmetic_eq_lem_15176
theorem convex_measure_eq_lem_7684 (h : ∀ v ∈ C, z v = z' v) (s) : zmodDef_6 p C z s = zmodDef_6 p C z' s := convex_measure_eq_zero_lem_892 p _ _ _ _ (combinatorics_graph_mem_of_zmod_lem h)
theorem sum_eq_zero_lem_144 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, tensorLiouvilleDef_126 (z v) u ≤ tensorLiouvilleDef_126 (zmodDef_6 p C z s) u := by
  simpa only [zmodDef_6, Finset.sum_map, zmod_mem_lem_30] using
    sum_le_lem_424 p (C.map (linear_recurrence_le_lem p)) (fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) (linear_recurrence_le_lem p s) u
theorem zmod_eq_zero_lem_16 (z : OnePoint (ZMod p) → M.F) (s) : zmodDef_6 p ∅ z s = 0 :=
  convex_measure_iff_lem_82.1 (le_antisymm (sum_le_lem_898 p _ _ _) (convex_measure_eq_zero_lem_728 _))
theorem combinatorics_graph_eq_of_zmod_lem_150 {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) : zmodDef_6 p C z s = z a := by
  rw [zmodDef_6, convex_measure_eq_lem_1262 p _ _ (N := {linear_recurrence_le_lem p a}) (by simpa using ha), convex_measure_eq_lem_750, zmod_mem_lem_30]
  intro w hw coeff_ne_zero_of_val_lem
  obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := Finset.mem_map.1 hw
  rw [zmod_mem_lem_30]
  exact h0 v core_arithmetic_eq_lem_15176 fun e => coeff_ne_zero_of_val_lem (by simp [e])

variable {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ C, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v))
include hn hk
theorem card_eq_lem_32 (s) : FilteredRingGrading.WittSubspacePointsNs4 n n' (zmodDef_6 p C z s) := convex_measure_prop_lem_498 p _ _ _ hn (combinatorics_graph_mem_of_zmod_lem hk)
theorem core_arithmetic_mem_lem_646 (c : ℝ≥0) (s) : zmodDef_6 p C (fun v => z v ⊞₂ c • n) s = zmodDef_6 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  simpa only [zmodDef_6, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    sum_mem_lem_820 p (C.map (linear_recurrence_le_lem p)) (fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) (linear_recurrence_le_lem p s) hn (combinatorics_graph_mem_of_zmod_lem hk) fun _ => c
theorem sum_mem_lem_1044 (s) : tensorLiouvilleDef_126 n (zmodDef_6 p C z s) = ∑ v ∈ C, tensorLiouvilleDef_126 n (z v) := by
  have h₁ := sum_eq_zero_lem_144 C z s n
  have h₂ := sum_eq_zero_lem_144 C z s n'
  have h₃ := (hn.polynomial_rings_iff_lem_330 _).1 (card_eq_lem_32 hn hk s)
  have h₄ : ∑ v ∈ C, tensorLiouvilleDef_126 (z v) n + ∑ v ∈ C, tensorLiouvilleDef_126 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => (hn.polynomial_rings_iff_lem_330 _).1 (hk v core_arithmetic_eq_lem_15176)
  simp only [convex_measure_eq_lem_500 n]
  linarith

end PlacedTensorLiouville.MatrixLinearNs370
