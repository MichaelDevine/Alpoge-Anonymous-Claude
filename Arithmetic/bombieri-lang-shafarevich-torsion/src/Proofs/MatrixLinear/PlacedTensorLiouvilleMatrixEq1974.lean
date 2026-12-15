module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_eq_lem_1974 (q : R) (U : M.Sub Unit) : U.suppSumDef (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  rw [suppSumDef]
  congr 1
  ext
  simp
theorem matrix_eq_lem_2682 (U : M.Sub Unit) : U.suppSumDef (fun _ : Unit => 1) = U := by rw [matrix_eq_lem_1974, one_smul, matrix_eq_lem]
theorem matrix_linear_eq_of_matrix_lem_1188 (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem v U = (U false).suppSumDef (fun j => v j false) ⊔ (U true).suppSumDef fun j => v j true := by
  simp [submodule_abs_le_of_matrix_lem, sup_comm]
theorem matrix_eq_lem_2216 (U : M.Sub Unit) : submodule_abs_le_of_matrix_lem (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [submodule_abs_le_of_matrix_lem] using matrix_eq_lem_2682 U
theorem matrix_eq_lem_180 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (fromCols v v') (Sum.elim U U') = submodule_abs_le_of_matrix_lem v U ⊔ submodule_abs_le_of_matrix_lem v' U' := by
  simp only [submodule_abs_le_of_matrix_lem, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem card_eq_lem_486 [DecidableEq ρ] (U : M.Sub Unit) : submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · exact (matrix_le_lem_6 _ (matrix_mem_lem_262 U).ge).trans (sum_le_of_matrix_lem_28 _ U)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine (Finset.le_sup (f := fun i => suppSumDef (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i) :) ?_
    refine matrix_linear_iff_lem_1240.2 ⟨x i, submodule_iff_lem_6.1 hx i, funext fun j => ?_⟩
    simp [one_apply, Pi.single_apply]
end CoreArithmeticNs170.Sub

theorem CoreArithmeticNs3316.witt_subspace_eq_of_witt_matrix_lem_8 {R : Type} [CommRing R] {A B : Type} {M : CoreArithmeticNs170.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : CoreArithmeticNs3316 R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : CoreArithmeticNs3316 R A ι) :
    ∃ e' : CoreArithmeticNs3316 R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | convex_measure_eq_lem_4092 _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.convex_measure_eq_lem_4092 b, by simp only [CoreArithmeticNs3316.eval, ha, hb]⟩
  | map t ht _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a.map t ht, by simp only [CoreArithmeticNs3316.eval, ha]⟩
  | IsMatrixIffPred12 t _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.IsMatrixIffPred12 t b, by simp only [CoreArithmeticNs3316.eval, ha, hb]⟩

theorem CoreArithmeticNs3316.convex_measure_eq_lem_190 {R : Type} [CommRing R] {A : Type} {M : CoreArithmeticNs170.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : CoreArithmeticNs3316 R A Unit, e.eval U = U a ⊔ U b := by
  refine ⟨((CoreArithmeticNs3316.gen a).convex_measure_eq_lem_4092 (.gen b)).map (fromCols 1 1) ⟨fromRows 1 0, fun _ _ => ?_⟩, ?_⟩
  · simp [fromCols_mul_fromRows]
  · simp only [CoreArithmeticNs3316.eval, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem]

namespace Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem matrix_linear_ne_lem_138 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.convex_measure_le_lem_2974 S _ S')

theorem core_arithmetic_eq_lem_10086 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (S ⊔ S') - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S' := by
  rw [← convex_measure_eq_lem_4834 ((T.L ι).sup_mem hS hS') hS', IsArtinGaloisLtPred2, T.matrix_linear_eq_lem_12718, T.convex_measure_eq_zero_lem_766 le_sup_right]
  simp

theorem matrix_linear_eq_lem_7400 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S' ≤ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S) : S = S' := by
  by_contra coeff_ne_zero_of_val_lem
  exact (T.toConvexMeasureNs1682.convex_measure_eq_lem_3082 ι (show (⟨S, hS⟩ : T.L ι) < ⟨S', hS'⟩ from le.lt_of_ne coeff_ne_zero_of_val_lem)).not_ge h

theorem core_arithmetic_le_lem_6302 (φ : ℝ) (hS : S ∈ T.C ι) : T.coreArithmeticDef_804 φ S ∈ T.L ι := T.prop_fld_1992 φ S hS
theorem matrix_linear_le_lem_758 (φ : ℝ) (hS : S ∈ T.C ι) : T.coreArithmeticDef_804 φ S ∈ T.C ι := T.prop_fld_1106 ι (core_arithmetic_le_lem_6302 φ hS)
theorem core_arithmetic_le_lem_3282 (φ : ℝ) (S : T.Sub ι) : S ≤ T.coreArithmeticDef_804 φ S := le_sup_left
theorem core_arithmetic_le_lem_3730 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.coreArithmeticDef_804 φ' S ≤ T.coreArithmeticDef_804 φ S :=
  sup_le_sup_left (convex_measure_le_lem_3892 h convex_measure_le_lem_3976) S

theorem matrix_linear_mem_lem_2784 (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.coreArithmeticDef_804 φ S)) : S ∈ T.L ι := by
  rw [convex_measure_iff_lem_172 hS, T.card_eq_of_matrix_lem_10 _ convex_measure_le_lem_3976 S hS]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (T.coreArithmeticDef_804 0 S) - c)) ENNReal.ofReal_ne_top
    (iSup_le fun φ => ?_)
  have le : T.coreArithmeticDef_804 φ S ≤ T.coreArithmeticDef_804 0 S := core_arithmetic_le_lem_3730 φ.cast_nonneg S
  have e : T.o.pow ι ⊔ S ⊔ T.tensorPower φ (T.o.pow ι) ≤ T.coreArithmeticDef_804 0 S :=
    sup_le (sup_le (le_sup_of_le_right (convex_measure_mem_lem_46 convex_measure_le_lem_3976).ge) le_sup_left) (le_sup_right.trans le)
  refine (T.convex_measure_le_lem_2076 e _).trans ?_
  have h₀ := core_arithmetic_le_lem_6302 0 hS
  have h₁ := core_arithmetic_le_lem_6302 φ hS
  refine (ENNReal.le_ofReal_iff_toReal_le (matrix_linear_ne_lem_138 h₀ h₁) (sub_nonneg.2 (h 0))).2 ?_
  refine (core_arithmetic_eq_lem_10086 h₀ h₁).trans_le ?_
  rw [sup_eq_left.2 le]
  linarith [h φ]
end Closed2

end PlacedTensorLiouville
