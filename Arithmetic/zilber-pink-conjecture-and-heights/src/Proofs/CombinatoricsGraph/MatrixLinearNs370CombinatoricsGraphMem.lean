module

public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

theorem combinatorics_graph_mem_of_zmod_lem {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p), P (Function.invFun (linear_recurrence_le_lem p) w) := by
  simpa [zmod_mem_lem_34] using h

theorem convex_measure_eq_lem_7684 (h : ∀ v ∈ C, z v = z' v) (s) : zmodDef_6 p C z s = zmodDef_6 p C z' s :=
  convex_measure_eq_zero_lem_892 p _ _ _ _ (combinatorics_graph_mem_of_zmod_lem h)

theorem sum_eq_zero_lem_144 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, tensorLiouvilleDef_126 (z v) u ≤ tensorLiouvilleDef_126 (zmodDef_6 p C z s) u := by
  simpa [zmodDef_6, zmod_mem_lem_34] using sum_le_lem_424 p (C.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p))
    (fun w => z (Function.invFun (linear_recurrence_le_lem p) w)) (linear_recurrence_le_lem p s) u

theorem zmod_eq_zero_lem_16 (z : OnePoint (ZMod p) → M.F) (s) : zmodDef_6 p ∅ z s = 0 :=
  (convex_measure_eq_zero_lem_892 p _ _ (fun _ => 0) _ (by simp)).trans (sum_eq_zero_lem_204 p _ _)

theorem combinatorics_graph_eq_of_zmod_lem_150 {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) :
    zmodDef_6 p C z s = z a := by
  rw [zmodDef_6, convex_measure_eq_lem_1262 p _ _ (Finset.singleton_subset_iff.2 (Finset.mem_map_of_mem _ ha)),
    convex_measure_eq_lem_750, zmod_mem_lem_34]
  simpa [zmod_mem_lem_34] using h0

private theorem sum_mem_lem_1206 {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') {N : Finset (OnePoint (AlgClosureLoc6 p))}
    {y : OnePoint (AlgClosureLoc6 p) → M.F} (hy : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (y v)) (t : OnePoint (AlgClosureLoc6 p)) :
    FilteredRingGrading.WittSubspacePointsNs4 n n' (convexMeasureDef_844 p N y t) ∧ tensorLiouvilleDef_126 (convexMeasureDef_844 p N y t) n = ∑ v ∈ N, tensorLiouvilleDef_126 (y v) n := by
  have e : ∑ v ∈ N, (tensorLiouvilleDef_126 (y v) n + tensorLiouvilleDef_126 (y v) n') = 0 :=
    Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => (hn.polynomial_rings_iff_lem_330 _).1 (hy v core_arithmetic_eq_lem_15176)
  rw [Finset.sum_add_distrib] at e
  have := convex_measure_le_lem_3018 hn (convexMeasureDef_844 p N y t)
  have := sum_le_lem_424 p N y t n
  have := sum_le_lem_424 p N y t n'
  exact ⟨(hn.polynomial_rings_iff_lem_330 _).2 (by linarith), by linarith⟩

variable {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ C, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v))
include hn hk

theorem card_eq_lem_32 (s) : FilteredRingGrading.WittSubspacePointsNs4 n n' (zmodDef_6 p C z s) :=
  (sum_mem_lem_1206 hn (combinatorics_graph_mem_of_zmod_lem hk) _).1

theorem core_arithmetic_mem_lem_646 (c : ℝ≥0) (s) :
    zmodDef_6 p C (fun v => z v ⊞₂ c • n) s = zmodDef_6 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  have hy := combinatorics_graph_mem_of_zmod_lem hk
  set N := C.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)
  set y : OnePoint (AlgClosureLoc6 p) → M.F := fun w => z (Function.invFun (linear_recurrence_le_lem p) w)
  set η := ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (((C.card : ℝ≥0) * c) • n)
  have hip (t) :
      tensorLiouvilleDef_126 ((submoduleDef p N y).convex_measure_eq_lem_120 t) (η.convex_measure_eq_lem_120 t) = ((C.card : ℝ≥0) * c : ℝ≥0) * ∑ v ∈ N, tensorLiouvilleDef_126 (y v) n := by
    rw [convex_measure_eq_lem_6696, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_eq_lem_5064, (sum_mem_lem_1206 hn hy t).2]
  have hlim := ConvexMeasureNs2026.ConvexMeasureNs1422.tendsto_eq_lem_522 (submoduleDef p N y) η
  simp only [hip] at hlim
  show convexMeasureDef_844 p N (fun w => y w ⊞₂ c • n) (linear_recurrence_le_lem p s) = convexMeasureDef_844 p N y (linear_recurrence_le_lem p s) ⊞₂ _
  rw [← convex_measure_eq_lem_6696, sum_mem_lem_514 p N y hn hy (fun _ => c), Finset.sum_const, Finset.card_map, nsmul_eq_mul,
    ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4980 _ _ _ ((hip _).trans (tendsto_const_nhds_iff.1 hlim)).le, convex_measure_eq_lem_6696, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_5472]

theorem sum_mem_lem_1044 (s) : tensorLiouvilleDef_126 n (zmodDef_6 p C z s) = ∑ v ∈ C, tensorLiouvilleDef_126 n (z v) := by
  simpa [zmodDef_6, zmod_mem_lem_34, convex_measure_eq_lem_500 n] using
    (sum_mem_lem_1206 hn (combinatorics_graph_mem_of_zmod_lem hk) (linear_recurrence_le_lem p s)).2

end PlacedTensorLiouville.MatrixLinearNs370
