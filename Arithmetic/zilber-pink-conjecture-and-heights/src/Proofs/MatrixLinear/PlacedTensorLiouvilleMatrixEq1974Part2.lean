module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_eq_lem_1974 (q : R) (U : M.Sub Unit) : U.suppSumDef (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  show U.map _ = _
  congr 1
  ext
  simp
theorem matrix_eq_lem_2682 (U : M.Sub Unit) : U.suppSumDef (fun _ : Unit => 1) = U := by rw [matrix_eq_lem_1974, one_smul, matrix_eq_lem]
theorem matrix_linear_eq_of_matrix_lem_1188 (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem v U = (U false).suppSumDef (fun j => v j false) ⊔ (U true).suppSumDef fun j => v j true := by
  simp only [submodule_abs_le_of_matrix_lem, Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, sup_comm]
theorem matrix_eq_lem_2216 (U : M.Sub Unit) : submodule_abs_le_of_matrix_lem (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [submodule_abs_le_of_matrix_lem] using matrix_eq_lem_2682 U
theorem matrix_eq_lem_180 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (fromCols v v') (Sum.elim U U') = submodule_abs_le_of_matrix_lem v U ⊔ submodule_abs_le_of_matrix_lem v' U' := by
  rw [submodule_abs_le_of_matrix_lem, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem card_eq_lem_486 [DecidableEq ρ] (U : M.Sub Unit) : submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := matrix_linear_iff_lem_1240.1 hx
    refine submodule_iff_lem_6.2 fun j => ?_
    rcases eq_or_ne j i with rfl | h
    · simpa using hw
    · convert U.1.zero_mem using 1
      funext
      simp [h]
  · have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]
    exact e ▸ Submodule.sum_mem _ fun i _ =>
      Finset.le_sup (f := fun i => suppSumDef (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i)
        (matrix_linear_iff_lem_1240.2 ⟨x i, submodule_iff_lem_6.1 hx i, rfl⟩)
end CoreArithmeticNs170.Sub

theorem CoreArithmeticNs3316.witt_subspace_eq_of_witt_matrix_lem_8 {R : Type} [CommRing R] {A B : Type} {M : CoreArithmeticNs170.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : CoreArithmeticNs3316 R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : CoreArithmeticNs3316 R A ι) :
    ∃ e' : CoreArithmeticNs3316 R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | convex_measure_eq_lem_4092 _ _ ih₁ ih₂ =>
    exact ⟨.convex_measure_eq_lem_4092 ih₁.choose ih₂.choose, by simp only [CoreArithmeticNs3316.eval, ih₁.choose_spec, ih₂.choose_spec]⟩
  | map t ht _ ih => exact ⟨.map t ht ih.choose, by simp only [CoreArithmeticNs3316.eval, ih.choose_spec]⟩
  | IsMatrixIffPred12 t _ _ ih₁ ih₂ =>
    exact ⟨.IsMatrixIffPred12 t ih₁.choose ih₂.choose,
      by simp only [CoreArithmeticNs3316.eval, ih₁.choose_spec, ih₂.choose_spec]⟩

theorem CoreArithmeticNs3316.convex_measure_eq_lem_190 {R : Type} [CommRing R] {A : Type} {M : CoreArithmeticNs170.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : CoreArithmeticNs3316 R A Unit, e.eval U = U a ⊔ U b := by
  have combinatorics_graph_eq_lem_462 : CoreArithmeticEvalNs (Matrix.fromCols (1 : Matrix Unit Unit R) (1 : Matrix Unit Unit R)) :=
    ⟨Matrix.fromRows (1 : Matrix Unit Unit R) (0 : Matrix Unit Unit R),
      fun _ _ => by simp [Matrix.fromCols_mul_fromRows]⟩
  refine ⟨.map _ combinatorics_graph_eq_lem_462
     (CoreArithmeticNs3316.convex_measure_eq_lem_4092 (ι := Unit) (κ := Unit) (.gen a) (.gen b)), ?_⟩
  simp only [CoreArithmeticNs3316.eval, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem]

namespace Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem matrix_linear_ne_lem_138 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem (N := T.toConvexMeasureNs1682) ⟨S, hS⟩ ⟨S', hS'⟩
theorem core_arithmetic_eq_lem_10086 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (S ⊔ S') - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S' := by
  rw [ConvexMeasureNs1682.matrix_eq_zero_lem_186 (N := T.toConvexMeasureNs1682) ⟨S ⊔ S', (T.L ι).sup_mem hS hS'⟩ ⟨S', hS'⟩,
    T.toCoreArithmeticNs3730.matrix_linear_eq_lem_12718, T.convex_measure_eq_zero_lem_766 le_sup_right, ENNReal.toReal_zero, sub_zero]
theorem matrix_linear_eq_lem_7400 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S' ≤ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S) : S = S' := by
  by_contra ne
  exact not_le.2 (T.toConvexMeasureNs1682.convex_measure_eq_lem_3082 ι (lt_of_le_of_ne (a := (⟨S, hS⟩ : T.L ι)) (b := ⟨S', hS'⟩) le
    (ne <| congrArg Subtype.val ·))) h
theorem core_arithmetic_le_lem_6302 (φ : ℝ) (hS : S ∈ T.C ι) : T.coreArithmeticDef_804 φ S ∈ T.L ι := T.prop_fld_1992 φ S hS
theorem matrix_linear_le_lem_758 (φ : ℝ) (hS : S ∈ T.C ι) : T.coreArithmeticDef_804 φ S ∈ T.C ι := T.prop_fld_1106 ι (core_arithmetic_le_lem_6302 φ hS)
theorem core_arithmetic_le_lem_3282 (φ : ℝ) (S : T.Sub ι) : S ≤ T.coreArithmeticDef_804 φ S := le_sup_left
theorem core_arithmetic_le_lem_3730 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.coreArithmeticDef_804 φ' S ≤ T.coreArithmeticDef_804 φ S :=
  sup_le_sup_left (convex_measure_le_lem_3892 h convex_measure_le_lem_3976) S
theorem matrix_linear_mem_lem_2784 (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.coreArithmeticDef_804 φ S)) : S ∈ T.L ι := by
  have ho : T.o.pow ι ∈ T.L ι := T.matrix_mem_lem_52 ι
  rw [convex_measure_iff_lem_172 hS, T.card_eq_of_matrix_lem_10 _ convex_measure_le_lem_3976 _ hS]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.o.pow ι ⊔ T.coreArithmeticDef_804 0 S) - c))
    (iSup_le fun n => ?_)
  rw [sup_assoc, T.toCoreArithmeticNs3730.matrix_linear_eq_lem_12718]
  change T.rel _ (T.coreArithmeticDef_804 n S) ≤ _
  rw [← ENNReal.ofReal_toReal (matrix_linear_ne_lem_138 ho (core_arithmetic_le_lem_6302 n hS)), core_arithmetic_eq_lem_10086 ho (core_arithmetic_le_lem_6302 n hS)]
  refine ENNReal.ofReal_le_ofReal (sub_le_sub ?_ (h n))
  exact (T.toConvexMeasureNs1682.convex_measure_eq_lem_3082 ι).monotone (a := ⟨_, (T.L ι).sup_mem ho (core_arithmetic_le_lem_6302 n hS)⟩)
    (b := ⟨_, (T.L ι).sup_mem ho (core_arithmetic_le_lem_6302 0 hS)⟩) (sup_le_sup_left (core_arithmetic_le_lem_3730 (Nat.cast_nonneg n) S) _)
end Closed2

end PlacedTensorLiouville
