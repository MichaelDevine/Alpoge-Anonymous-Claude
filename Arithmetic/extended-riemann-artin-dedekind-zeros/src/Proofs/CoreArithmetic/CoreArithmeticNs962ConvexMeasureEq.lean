module
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6
public import Proofs.CoreArithmetic.MatrixLinearNs370AbsSumMem

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}
theorem convex_measure_eq_lem_7684 (h : ∀ v ∈ C, z v = z' v) : zmodDef_6 p C z s = zmodDef_6 p C z' s :=
  convex_measure_eq_zero_lem_892 p _ _ _ _ (Finset.forall_mem_map.2 fun v core_arithmetic_eq_lem_15176 => by simp only [zmod_mem_lem_34, h v core_arithmetic_eq_lem_15176])
theorem sum_eq_zero_lem_144 (u : M.F) : ∑ v ∈ C, tensorLiouvilleDef_126 u (z v) ≤ tensorLiouvilleDef_126 u (zmodDef_6 p C z s) := by
  simpa [convex_measure_eq_lem_500 u, zmod_mem_lem_34, zmodDef_6] using
    sum_le_lem_424 p (C.map (linear_recurrence_le_lem p)) (fun w => z (Function.invFun (linear_recurrence_le_lem p) w)) (linear_recurrence_le_lem p s) u
private theorem sum_mem_of_zmod_lem_48 {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ C, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v))
    (b : OnePoint (ZMod p) → ℝ≥0) : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (zmodDef_6 p C z s) ∧
      zmodDef_6 p C (fun v => z v ⊞₂ b v • n) s = zmodDef_6 p C z s ⊞₂ (∑ v ∈ C, b v) • n := by
  have hk' : ∀ w ∈ C.map (linear_recurrence_le_lem p), FilteredRingGrading.WittSubspacePointsNs4 n n' (z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) w)) :=
    Finset.forall_mem_map.2 fun v core_arithmetic_eq_lem_15176 => by rw [zmod_mem_lem_34]; exact hn.convex_measure_iff_lem_44.2 (hk v core_arithmetic_eq_lem_15176)
  have e := sum_mem_lem_820 p _ _ (linear_recurrence_le_lem p s) hn hk' fun w => b (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) w)
  simp only [Finset.sum_map, zmod_mem_lem_34] at e
  exact ⟨hn.convex_measure_iff_lem_44.1 (convex_measure_prop_lem_498 p _ _ _ hn hk'), e⟩
open Classical in
theorem core_arithmetic_mem_lem_646 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v)) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (zmodDef_6 p C z s) ∧
      ∀ a ∈ C, zmodDef_6 p C (fun v => if v = a then z v ⊞₂ n else z v) s = zmodDef_6 p C z s ⊞₂ n := by
  refine ⟨(sum_mem_of_zmod_lem_48 hn hk 0).1, fun a ha => ?_⟩
  have e := (sum_mem_of_zmod_lem_48 (s := s) hn hk fun v => if v = a then 1 else 0).2
  rw [Finset.sum_ite_eq', ite_eq_left ha, one_smul] at e; rw [← e]
  exact convex_measure_eq_lem_7684 fun v _ => by split_ifs <;> simp [convex_measure_eq_lem_2852]
theorem core_arithmetic_eq_of_sum_zmod_lem {P : Set M.F} (hP : ConvexMeasureConeNs22 P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, CombinatoricsGraphNs372 P (x v) (φ v))
    {y : M.F} (hy : CombinatoricsGraphNs372 P y fun u => ∑ v ∈ C, φ v u) :
    zmodDef_6 p C (fun v => z v ⊞₂ x v) s = zmodDef_6 p C z s ⊞₂ y := by
  classical
  have key : ∀ T ⊆ C, ∃ w, CombinatoricsGraphNs372 P w (fun u => ∑ v ∈ T, φ v u) ∧
      zmodDef_6 p C (fun v => if v ∈ T then z v ⊞₂ x v else z v) s = zmodDef_6 p C z s ⊞₂ w := by
    intro T; induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨0, (CombinatoricsGraphNs372.mvpoly_poly_eq_lem_20 hP).congr fun u _ => by simp, by simp [convex_measure_eq_lem_2852]⟩
    | insert a T ha ih =>
      intro hT; obtain ⟨w, hw, e⟩ := ih ((Finset.subset_insert a T).trans hT)
      obtain ⟨h_step_hyp_27146, o, k⟩ := (hx a).convex_measure_exists_lem_304
      have st := (core_arithmetic_mem_lem_646 (s := s) (z := fun v => if v ∈ T then z v ⊞₂ x v else z v) o
        fun v core_arithmetic_eq_lem_15176 => k _ (by split_ifs; exacts [hP.box _ (hz v core_arithmetic_eq_lem_15176) _ (hx v).mem, hz v core_arithmetic_eq_lem_15176])).2 a
        (hT (Finset.mem_insert_self a T))
      rw [e, ConvexMeasureNs1122.convex_measure_eq_lem_18 o (core_arithmetic_mem_lem_646 o fun v core_arithmetic_eq_lem_15176 => k _ (hz v core_arithmetic_eq_lem_15176)).1 (k _ hw.mem), ← convex_measure_eq_lem_7684] at st
      · exact ⟨w ⊞₂ x a, (hw.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm],
          st⟩
      · intro v _; by_cases hva : v = a <;> simp [hva, ha]
  obtain ⟨w, hw, e⟩ := key C subset_rfl
  rw [← CombinatoricsGraphNs372.convex_measure_mem_lem_14 hw hy fun _ _ => rfl, ← e]; exact convex_measure_eq_lem_7684 fun v core_arithmetic_eq_lem_15176 => by rw [ite_eq_left core_arithmetic_eq_lem_15176]
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
