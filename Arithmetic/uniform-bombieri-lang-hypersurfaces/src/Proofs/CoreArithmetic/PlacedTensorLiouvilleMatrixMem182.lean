module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs3142
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq1974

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
  exact congrArg W.U (by simp [CoreArithmeticModelNs2.coreArithmeticDef_1278, CoreArithmeticNs3142.mvpolyPolyDef_12])

theorem core_arithmetic_mem_of_matrix_lem_28 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → CoreArithmeticNs3142 Q)
    (core_arithmetic_eq_lem_15176 : (CoreArithmeticNs3142.matrix_linear_ne_zero_lem_22 v l).CoreArithmeticModelNs Q) : CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => W.U (l i)) = f (CoreArithmeticNs3142.matrix_linear_ne_zero_lem_22 v l) := by
  have e : ∀ φ, W.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (W.C.coreArithmeticDef_804 φ (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => W.U (l i))) = f ((CoreArithmeticNs3142.matrix_linear_ne_zero_lem_22 v l).coreArithmeticDef_804 φ) :=
    fun φ => (W.value φ v l).trans (sub_eq_iff_eq_add.2 (CoreArithmeticNs3142.card_eq_of_matrix_lem φ v l))
  have hL := Closed2.matrix_linear_mem_lem_2784 (Closed2.convex_measure_mem_of_matrix_lem_4 v fun i => W.mem (l i))
    fun φ => (hf.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_le_lem_3282 hQ.zero core_arithmetic_eq_lem_15176 φ).trans (e φ).ge
  exact ⟨hL, tendsto_nhds_unique ((Closed2.tendsto_eq_lem_68 hL).congr e) (hf.tendsto_eq_lem_146 hQ h core_arithmetic_eq_lem_15176)⟩

theorem core_arithmetic_mem_lem_754 (l : CoreArithmeticNs3142 Q) : W.U l ∈ W.C.L Unit := by
  have := (core_arithmetic_mem_of_matrix_lem_28 W 1 (fun _ : Unit => l) (WittSubspaceNs1120.core_arithmetic_eq_lem_3492 (fun _ => l.mem) _)).1
  rwa [CoreArithmeticNs170.Sub.matrix_eq_lem_2216] at this

open Classical in
def coreArithmeticDef_1544 (x : ConvexMeasureNs406 N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem core_arithmetic_eq_lem_410 {x : ConvexMeasureNs406 N} (hx : Q x) : coreArithmeticDef_1544 W x = W.U ⟨x, hx, 0⟩ := dite_eq_left hx

theorem core_arithmetic_eq_lem_16910 : coreArithmeticDef_1544 W ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = W.C.o := (core_arithmetic_eq_lem_410 W hQ.zero).trans W.prop_fld_522

theorem core_arithmetic_eq_lem_17902 : W.C.toConvexMeasureNs1682.GeneralPosition fun p : {x // Q x} × ℝ => W.C.tensorPower p.2 (coreArithmeticDef_1544 W p.1.1) := by
  refine ⟨fun p => Closed2.tendsto_mem_lem_8 _ (core_arithmetic_eq_lem_410 W p.1.2 ▸ core_arithmetic_mem_lem_754 W _), fun ι _ S hS ε hε => ?_⟩
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := CoreArithmeticNs3316.witt_subspace_eq_of_witt_matrix_lem_8 (V := fun p : {x // Q x} × ℝ => W.C.tensorPower p.2 (coreArithmeticDef_1544 W p.1.1))
    (U := fun p : CoreArithmeticNs3142 Q × ℝ => W.C.coreArithmeticDef_804 p.2 (W.U p.1)) (fun p => by
      have := CoreArithmeticNs3316.convex_measure_eq_lem_190 (fun p : {x // Q x} × ℝ => W.C.tensorPower p.2 (coreArithmeticDef_1544 W p.1.1)) (⟨p.1.x, p.1.mem⟩, -p.1.β)
        (⟨_, hQ.zero⟩, p.2)
      rwa [core_arithmetic_eq_lem_16910, core_arithmetic_eq_lem_410 W p.1.mem, ← matrix_mem_lem_182, ← CoreArithmeticNs170.Sub.matrix_mem_lem_262 W.C.o] at this) e
  exact ⟨e', matrix_linear_eq_zero_lem_1192 ▸ he⟩

def coreArithmeticDef_904 : ConvexMeasureNs1674 Q f where
  T := W.C
  U := coreArithmeticDef_1544 W
  U_zero := core_arithmetic_eq_lem_16910 W
  mem _ hx := core_arithmetic_eq_lem_410 W hx ▸ W.mem _
  gen := core_arithmetic_eq_lem_17902 W
  value s hs := by
    have := (core_arithmetic_mem_of_matrix_lem_28 W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
    simp only [matrix_mem_lem_182 W ⟨_, _, s.β _⟩, ← core_arithmetic_eq_lem_410] at this
    exact this
end CoreArithmeticModelNs2

end PlacedTensorLiouville
