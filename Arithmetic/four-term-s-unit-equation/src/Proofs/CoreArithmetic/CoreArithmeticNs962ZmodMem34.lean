module

public import Proofs.ConvexMeasure.MatrixLinearNs370AlgClosureLoc6
public import Proofs.CombinatoricsGraph.MatrixLinearNs370AbsSumMem

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}

private theorem zmod_mem_lem_34 (v : OnePoint (ZMod p)) : Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem p v) = v :=
  Function.leftInverse_invFun (linear_recurrence_le_lem p).injective v

private theorem core_arithmetic_mem_of_zmod_lem_4 {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ v ∈ C.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p), P (Function.invFun (linear_recurrence_le_lem p) v) := fun v core_arithmetic_eq_lem_15176 => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  rw [zmod_mem_lem_34]
  exact h w hw

theorem convex_measure_eq_lem_7684 (h : ∀ v ∈ C, z v = z' v) : zmodDef_6 p C z s = zmodDef_6 p C z' s :=
  convex_measure_eq_zero_lem_892 p _ _ _ _ (core_arithmetic_mem_of_zmod_lem_4 h)

theorem sum_eq_zero_lem_144 (u : M.F) : ∑ v ∈ C, tensorLiouvilleDef_126 u (z v) ≤ tensorLiouvilleDef_126 u (zmodDef_6 p C z s) := by
  have := sum_le_lem_424 p (C.map (linear_recurrence_le_lem p)) (fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) (linear_recurrence_le_lem p s) u
  simp only [Finset.sum_map, zmod_mem_lem_34, convex_measure_eq_lem_500 _ u] at this
  exact this

open Classical in
theorem core_arithmetic_mem_lem_646 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v)) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (zmodDef_6 p C z s) ∧
      ∀ a ∈ C, zmodDef_6 p C (fun v => if v = a then z v ⊞₂ n else z v) s = zmodDef_6 p C z s ⊞₂ n := by
  have polynomial_rings_prop_lem_2038 := core_arithmetic_mem_of_zmod_lem_4 fun v core_arithmetic_eq_lem_15176 => (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 hn _).2 (hk v core_arithmetic_eq_lem_15176)
  refine ⟨(FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 hn _).1 (convex_measure_prop_lem_498 p _ _ _ hn polynomial_rings_prop_lem_2038), fun a ha => ?_⟩
  have := sum_mem_lem_820 p _ _ (linear_recurrence_le_lem p s) hn polynomial_rings_prop_lem_2038 fun v => if Function.invFun (linear_recurrence_le_lem p) v = a then 1 else 0
  simp only [Finset.sum_map, zmod_mem_lem_34, Finset.sum_ite_eq', ha, ite_true, one_smul] at this
  refine Eq.trans (convex_measure_eq_zero_lem_892 p _ _ _ _ fun v _ => ?_) this
  split_ifs <;> simp [*]

theorem core_arithmetic_eq_of_sum_zmod_lem {P : Set M.F} (hP : ConvexMeasureConeNs22 P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, CombinatoricsGraphNs372 P (x v) (φ v)) {y : M.F}
    (hy : CombinatoricsGraphNs372 P y fun u => ∑ v ∈ C, φ v u) : zmodDef_6 p C (fun v => z v ⊞₂ x v) s = zmodDef_6 p C z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ C, ∃ y, CombinatoricsGraphNs372 P y (fun u => ∑ v ∈ D, φ v u) ∧
      zmodDef_6 p C (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = zmodDef_6 p C z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, CombinatoricsGraphNs372.mvpoly_poly_eq_lem_20 hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', matrix_linear_eq_lem_3368, par⟩ := (hx a).convex_measure_exists_lem_304
      have mem : ∀ v ∈ C, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v core_arithmetic_eq_lem_15176 => by
        split_ifs
        exacts [hP.box _ (hz v core_arithmetic_eq_lem_15176) _ (hx v).mem, hz v core_arithmetic_eq_lem_15176]
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 (core_arithmetic_mem_lem_646 matrix_linear_eq_lem_3368 fun v core_arithmetic_eq_lem_15176 => par _ (hz v core_arithmetic_eq_lem_15176)).1 (par y hy.mem), ← e,
        ← (core_arithmetic_mem_lem_646 matrix_linear_eq_lem_3368 fun v core_arithmetic_eq_lem_15176 => par _ (mem v core_arithmetic_eq_lem_15176)).2 a (hD (Finset.mem_insert_self a D))]
      refine convex_measure_eq_lem_7684 fun v _ => ?_
      by_cases core_arithmetic_eq_lem_15176 : v = a
      · simp [core_arithmetic_eq_lem_15176, ha]
      · simp [core_arithmetic_eq_lem_15176]
  obtain ⟨y', hy', e⟩ := part C subset_rfl
  rw [hy.convex_measure_mem_lem_14 hy' fun _ _ => rfl, ← e]
  exact convex_measure_eq_lem_7684 fun v core_arithmetic_eq_lem_15176 => (ite_eq_left core_arithmetic_eq_lem_15176).symm

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
