module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq1974
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixInjEq

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs3316
variable {R : Type} [CommRing R] {A : Type}

theorem core_arithmetic_eq_of_matrix_lem_494 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (e : κ → CoreArithmeticNs3316 R A Unit)
    (B : CoreArithmeticNs3316 R A ρ) : ∃ E : CoreArithmeticNs3316 R A ρ, ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit),
      E.eval U = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  unfold CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨B, fun M U => by simp⟩
  | insert i s _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨((e i).convex_measure_eq_lem_4092 E).map (fromCols (of fun j _ => v j i) 1) (matrix_eq_lem_1922 _), fun M U => ?_⟩
    simp only [CoreArithmeticNs3316.eval]
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem, hE, Finset.sup_insert, sup_assoc]
    rfl
end CoreArithmeticNs3316

namespace Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem CoreArithmeticNs2624.convex_measure_mem_lem_14 {s : Set (T.Sub ι)} (h : T.CoreArithmeticNs2624 s S) (h' : T.CoreArithmeticNs2624 s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem core_arithmetic_ne_lem_116 (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.tensorPower φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.matrix_linear_eq_lem_12718]
  exact matrix_linear_ne_lem_138 (core_arithmetic_le_lem_6302 φ hS) (tendsto_mem_lem_8 φ (T.matrix_mem_lem_52 ι))

theorem tendsto_eq_lem_460 {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toCoreArithmeticNs3730.MatrixLinearExpansionNs l A fun _ => T.coreArithmeticDef_804 φ S) : Tendsto (fun t => T.coeffAbsSumDef (A t) φ) l (𝓝 (T.coeffAbsSumDef S φ)) := by
  refine (ENNReal.tendsto_toReal (core_arithmetic_ne_lem_116 hS φ)).comp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add_const (T.rel S (T.tensorPower φ (T.o.pow ι))) h) (fun t => T.convex_measure_le_lem_2076 (le t) _)
    fun t => (T.convex_measure_le_lem_2974 _ (T.coreArithmeticDef_804 φ S) _).trans_eq ?_
  rw [coreArithmeticDef_804, T.matrix_linear_eq_lem_12718]

theorem core_arithmetic_eq_of_matrix_lem_522 {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toCoreArithmeticNs3730.MatrixLinearExpansionNs l (A i) fun _ => T.coreArithmeticDef_804 φ (B i)) :
    T.toCoreArithmeticNs3730.MatrixLinearExpansionNs l (fun t => CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => A i t) fun _ => T.coreArithmeticDef_804 φ (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v B) := by
  refine CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_eq_lem_14746 fun i hi => .core_arithmetic_prop_of_tendsto_lem_26 (h i) (.of_forall fun t => ?_)
  refine le_trans (T.convex_measure_le_lem_3936 _ ?_) (T.convex_measure_le_of_mono_lem (of fun j _ => v j i) _ _)
  rw [coreArithmeticDef_804, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, ← convex_measure_eq_of_matrix_lem_154 φ _ convex_measure_le_lem_3976]
  exact sup_le_sup (Finset.le_sup (f := fun i => CoreArithmeticNs170.Sub.suppSumDef (fun j => v j i) (B i)) hi)
    ((submodule_abs_le_lem_32 φ (T.matrix_mem_fld_2 _ _ convex_measure_le_lem_3976) convex_measure_le_lem_3976).2 (CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 _ _))

theorem core_arithmetic_eq_lem_18956 (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.coeffAbsSumDef (T.o.pow ι ⊓ S) φ = (T.rel S (T.tensorPower φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  have le : T.tensorPower φ (T.o.pow ι) ≤ T.o.pow ι := T.polynomial_rings_le_lem_388 φ hφ _ convex_measure_le_lem_3976
  have e := T.rel_add (inf_le_inf_left S le) (inf_le_left : S ⊓ T.o.pow ι ≤ S)
  have e' : T.rel (S ⊓ T.o.pow ι) (S ⊓ T.tensorPower φ (T.o.pow ι)) = T.rel (T.o.pow ι ⊓ S) (T.tensorPower φ (T.o.pow ι)) := by
    rw [inf_comm S (T.o.pow ι)]
    exact T.matrix_linear_le_lem_34 (by rw [← inf_assoc, inf_assoc _ S S, inf_idem])
  rw [T.prop_fld_2318, T.prop_fld_2318, e'] at e
  rw [e, ENNReal.toReal_add (tendsto_ne_lem_8 hS) (core_arithmetic_ne_lem_116 ((T.C ι).inf_mem convex_measure_le_lem_3976 hS) φ), add_sub_cancel_left,
    coeffAbsSumDef]
end Closed2

end PlacedTensorLiouville
