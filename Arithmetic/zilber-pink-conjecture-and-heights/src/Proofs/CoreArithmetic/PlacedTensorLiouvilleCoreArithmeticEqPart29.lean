module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq1974Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixInjEqPart2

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
  suffices h : ∀ s : Finset κ, ∃ E : CoreArithmeticNs3316 R A ρ, ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit),
      E.eval U = (s.sup fun i => CoreArithmeticNs170.Sub.suppSumDef (fun j => v j i) ((e i).eval U)) ⊔ B.eval U from h Finset.univ
  exact fun s => Finset.induction_on s ⟨B, fun M U => by simp⟩ fun i s _ ⟨E, hE⟩ =>
    ⟨.map (Matrix.fromCols (Matrix.of fun j (_ : Unit) => v j i) 1) (matrix_eq_lem_1922 _)
        (.convex_measure_eq_lem_4092 (e i) E),
      fun M U => by
        rw [CoreArithmeticNs3316.eval, CoreArithmeticNs3316.eval, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem, hE, Finset.sup_insert,
          ← sup_assoc]
        rfl⟩
end CoreArithmeticNs3316

namespace Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem CoreArithmeticNs2624.convex_measure_mem_lem_14 {s : Set (T.Sub ι)} (h : T.CoreArithmeticNs2624 s S) (h' : T.CoreArithmeticNs2624 s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem core_arithmetic_ne_lem_116 (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.tensorPower φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.matrix_linear_eq_lem_12718]
  exact matrix_linear_ne_lem_138 (T.prop_fld_1992 φ S hS) (tendsto_mem_lem_8 φ (T.matrix_mem_lem_52 ι))

theorem tendsto_eq_lem_460 {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toCoreArithmeticNs3730.MatrixLinearExpansionNs l A fun _ => T.coreArithmeticDef_804 φ S) : Tendsto (fun t => T.coeffAbsSumDef (A t) φ) l (𝓝 (T.coeffAbsSumDef S φ)) := by
  refine (ENNReal.tendsto_toReal (core_arithmetic_ne_lem_116 hS φ)).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := T.rel S (T.tensorPower φ (T.o.pow ι)))).add h)
    (fun t => T.convex_measure_le_lem_2076 (le t) _) fun t => (T.convex_measure_le_lem_2974 _ (T.coreArithmeticDef_804 φ S) _).trans ?_)
  rw [coreArithmeticDef_804, T.matrix_linear_eq_lem_12718, add_comm]

theorem core_arithmetic_eq_of_matrix_lem_522 {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toCoreArithmeticNs3730.MatrixLinearExpansionNs l (A i) fun _ => T.coreArithmeticDef_804 φ (B i)) :
    T.toCoreArithmeticNs3730.MatrixLinearExpansionNs l (fun t => CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => A i t) fun _ => T.coreArithmeticDef_804 φ (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v B) := by
  refine CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_eq_lem_14746 (s := Finset.univ)
    (F := fun i t => CoreArithmeticNs170.Sub.suppSumDef (fun j => v j i) (A i t)) fun i _ => ?_
  refine (CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_prop_of_tendsto_lem_26 (A := fun t => CoreArithmeticNs170.Sub.suppSumDef (fun j => v j i) (A i t))
    (B := fun _ => CoreArithmeticNs170.Sub.suppSumDef (fun j => v j i) (T.coreArithmeticDef_804 φ (B i))) (h i) (.of_forall fun t =>
      (T.core_arithmetic_eq_of_matrix_lem_388 _ _ _).le.trans (T.convex_measure_le_lem_3936 _ le_sup_left))).mono
    (.of_forall fun _ => le_rfl) (.of_forall fun _ => ?_)
  show CoreArithmeticNs170.Sub.suppSumDef (fun j => v j i) (B i ⊔ T.tensorPower φ (T.o.pow Unit)) ≤ CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v B ⊔ T.tensorPower φ (T.o.pow ι)
  rw [matrix_mem_lem_262, convex_measure_eq_lem_7308 φ (by simpa only [matrix_mem_lem_262] using (convex_measure_le_lem_3976 : T.o.pow Unit ∈ T.C Unit))]
  refine (CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _).le.trans (sup_le_sup
    (Finset.le_sup (f := fun i => CoreArithmeticNs170.Sub.suppSumDef (fun j => v j i) (B i)) (Finset.mem_univ i)) ?_)
  refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.1 hx
  exact CoreArithmeticNs170.Sub.submodule_iff_lem_6.2 fun k => (T.tensorPower φ T.o).1.smul_mem (v k i) hw

theorem core_arithmetic_eq_lem_18956 (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.coeffAbsSumDef (T.o.pow ι ⊓ S) φ = (T.rel S (T.tensorPower φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  set O := T.o.pow ι
  have hP : T.tensorPower φ O ≤ O := T.polynomial_rings_le_lem_388 φ hφ _ convex_measure_le_lem_3976
  have hc : S ⊓ O ⊓ (S ⊓ T.tensorPower φ O) = S ⊓ O ⊓ T.tensorPower φ O := by simp only [inf_assoc, inf_left_comm, inf_left_idem]
  have split : T.rel S (T.tensorPower φ O) = T.rel S O + T.rel (O ⊓ S) (T.tensorPower φ O) := by
    rw [← T.prop_fld_2318 S (T.tensorPower φ O), T.rel_add (inf_le_inf_left S hP) inf_le_left, T.prop_fld_2318,
      inf_comm O S, T.matrix_linear_le_lem_34 hc]
  rw [coeffAbsSumDef, split, ENNReal.toReal_add (tendsto_ne_lem_8 hS) (core_arithmetic_ne_lem_116 ((T.C ι).inf_mem convex_measure_le_lem_3976 hS) φ)]
  ring
end Closed2

end PlacedTensorLiouville
