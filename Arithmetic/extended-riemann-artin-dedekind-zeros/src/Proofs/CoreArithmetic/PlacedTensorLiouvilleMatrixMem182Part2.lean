module
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs3142Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq1974Part2

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {Q : ConvexMeasureNs406 N → Prop} {J f : MatrixStruct66 N} {Δ : ℕ → MatrixStruct66 N}
  {hQ : CoreArithmeticModelNs6 Q} {h : IsModel Q J Δ} {hf : CoreArithmeticModelNs2 Q J f} (W : (hf.coreArithmeticDef_1278 hQ h).Real)

namespace CoreArithmeticModelNs2
theorem matrix_mem_lem_182 (l : CoreArithmeticNs3142 Q) : W.U l = W.C.tensorPower (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.prop_fld_1348]
  exact congrArg W.U (show l = CoreArithmeticNs3142.mvpolyPolyDef_12 l.β ⟨l.x, l.mem, 0⟩ by cases l; simp [CoreArithmeticNs3142.mvpolyPolyDef_12])

theorem core_arithmetic_mem_of_matrix_lem_28 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q)
    (core_arithmetic_eq_lem_15176 : (CoreArithmeticNs3142.matrix_linear_ne_zero_lem_22 v l).CoreArithmeticModelNs Q) : CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => W.U (l i)) = f (CoreArithmeticNs3142.matrix_linear_ne_zero_lem_22 v l) := by
  have hC := Closed2.convex_measure_mem_of_matrix_lem_4 v fun i => W.mem (l i)
  have hvol : ∀ φ, W.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (W.C.coreArithmeticDef_804 φ (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => W.U (l i))) =
      f ((CoreArithmeticNs3142.matrix_linear_ne_zero_lem_22 v l).coreArithmeticDef_804 φ) := fun φ => by
    rw [W.value]
    show CoreArithmeticNs3142.inj_exists_of_matrix_lem f φ v l - _ = _
    rw [CoreArithmeticNs3142.card_eq_of_matrix_lem]
    ring
  have hL := Closed2.matrix_linear_mem_lem_2784 hC fun φ => by rw [hvol]; exact hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_le_lem_3282 hQ.zero core_arithmetic_eq_lem_15176 φ
  exact ⟨hL, tendsto_nhds_unique (Closed2.tendsto_eq_lem_68 hL)
    ((CoreArithmeticModelNs2.tendsto_eq_lem_146 hQ h hf core_arithmetic_eq_lem_15176).congr fun φ => (hvol φ).symm)⟩

theorem core_arithmetic_mem_lem_754 (l : CoreArithmeticNs3142 Q) : W.U l ∈ W.C.L Unit := by
  have core_arithmetic_eq_lem_15176 : (CoreArithmeticNs3142.matrix_linear_ne_zero_lem_22 (1 : Matrix Unit Unit ℤ) fun _ => l).CoreArithmeticModelNs Q :=
    WittSubspaceNs1120.core_arithmetic_eq_lem_3492 (fun _ => l.mem) _
  simpa only [CoreArithmeticNs170.Sub.matrix_eq_lem_2216] using (core_arithmetic_mem_of_matrix_lem_28 W 1 (fun _ => l) core_arithmetic_eq_lem_15176).1

open Classical in
def coreArithmeticDef_1544 (x : ConvexMeasureNs406 N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem core_arithmetic_eq_lem_410 {x : ConvexMeasureNs406 N} (hx : Q x) : coreArithmeticDef_1544 W x = W.U ⟨x, hx, 0⟩ := by simp [coreArithmeticDef_1544, hx]

theorem core_arithmetic_eq_lem_16910 : coreArithmeticDef_1544 W ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = W.C.o := by rw [core_arithmetic_eq_lem_410 W hQ.zero]; exact W.prop_fld_522

theorem core_arithmetic_eq_lem_17902 : W.C.toConvexMeasureNs1682.GeneralPosition fun p : {x // Q x} × ℝ => W.C.tensorPower p.2 (coreArithmeticDef_1544 W p.1.1) := by
  refine ⟨fun p => ?_, fun ι _ S hS ε hε => ?_⟩
  · show W.C.tensorPower p.2 (coreArithmeticDef_1544 W p.1.1) ∈ W.C.L Unit
    rw [core_arithmetic_eq_lem_410 W p.1.2]; exact Closed2.tendsto_mem_lem_8 _ (core_arithmetic_mem_lem_754 W _)
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := CoreArithmeticNs3316.witt_subspace_eq_of_witt_matrix_lem_8 (U := fun p : CoreArithmeticNs3142 Q × ℝ => W.C.coreArithmeticDef_804 p.2 (W.U p.1)) (fun a => by
    obtain ⟨d, hd⟩ := CoreArithmeticNs3316.convex_measure_eq_lem_190 (fun p : {x // Q x} × ℝ => W.C.tensorPower p.2 (coreArithmeticDef_1544 W p.1.1))
      (⟨a.1.x, a.1.mem⟩, -a.1.β) (⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, hQ.zero⟩, a.2)
    refine ⟨d, hd.trans ?_⟩
    dsimp only
    rw [Closed2.coreArithmeticDef_804, Closed2.matrix_mem_lem_262, core_arithmetic_eq_lem_16910, core_arithmetic_eq_lem_410 W a.1.mem, ← matrix_mem_lem_182 W a.1]) e
  exact ⟨e', by rw [matrix_linear_eq_zero_lem_1192]; exact he⟩

def coreArithmeticDef_904 : ConvexMeasureNs1674 Q f where
  T := W.C
  U := coreArithmeticDef_1544 W
  U_zero := core_arithmetic_eq_lem_16910 W
  mem _ hx := by rw [core_arithmetic_eq_lem_410 W hx]; exact W.mem _
  gen := core_arithmetic_eq_lem_17902 W
  value s hs := by
    have e : (fun i => W.C.tensorPower (-s.β i) (coreArithmeticDef_1544 W (s.x i))) = fun i => W.U ⟨s.x i, hs.1 i, s.β i⟩ :=
      funext fun i => by rw [core_arithmetic_eq_lem_410 W (hs.1 i)]; exact (matrix_mem_lem_182 W ⟨s.x i, hs.1 i, s.β i⟩).symm
    show W.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem s.v fun i => W.C.tensorPower (-s.β i) (coreArithmeticDef_1544 W (s.x i))) = f s
    rw [e]; exact (core_arithmetic_mem_of_matrix_lem_28 W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
end CoreArithmeticModelNs2

end PlacedTensorLiouville
