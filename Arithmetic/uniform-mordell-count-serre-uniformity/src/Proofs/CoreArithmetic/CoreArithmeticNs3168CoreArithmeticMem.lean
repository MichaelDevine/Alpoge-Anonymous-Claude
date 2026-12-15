module

public import Proofs.WittSubspace.PlacedTensorLiouvilleClosed2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3168
open Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem core_arithmetic_mem_lem_362 (t : ℝ) (hS : S ∈ T.L ι) : T.tensorPower t S = (T.shift (-t) ι ⟨S, hS⟩).1 := T.prop_fld_156 t ⟨S, hS⟩

theorem tendsto_mem_lem_8 (t : ℝ) (hS : S ∈ T.L ι) : T.tensorPower t S ∈ T.L ι := by
  rw [core_arithmetic_mem_lem_362 t hS]
  exact Subtype.prop _

theorem core_arithmetic_mem_lem_94 (s t : ℝ) (hS : S ∈ T.L ι) : T.tensorPower (s + t) S = T.tensorPower s (T.tensorPower t S) := by
  rw [core_arithmetic_mem_lem_362 _ hS, core_arithmetic_mem_lem_362 t hS, T.prop_fld_156, neg_add, T.shift_add]

theorem core_arithmetic_eq_lem_2536 (hS : S ∈ T.L ι) : T.tensorPower 0 S = S := by
  have h : T.shift 0 ι ⟨S, hS⟩ = ⟨S, hS⟩ := (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
  rw [core_arithmetic_mem_lem_362 _ hS, neg_zero, h]

theorem core_arithmetic_le_lem_2066 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') : T.tensorPower t S ≤ T.tensorPower t S' := by
  rw [core_arithmetic_mem_lem_362 t hS, core_arithmetic_mem_lem_362 t hS']
  exact (T.shift (-t) ι).monotone (show (⟨S, hS⟩ : T.L ι) ≤ ⟨S', hS'⟩ from h)

theorem matrix_mem_lem_190 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel (T.tensorPower t S) (T.tensorPower t S') = T.rel S S' := by
  rw [core_arithmetic_mem_lem_362 t hS, core_arithmetic_mem_lem_362 t hS', T.prop_fld_192]

theorem core_arithmetic_eq_of_matrix_lem_558 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.tensorPower t (S.map g ⊔ B) = (T.tensorPower t S).map g ⊔ T.tensorPower t B := by
  rw [core_arithmetic_mem_lem_362 t (T.matrix_mem_fld g S hS B hB), core_arithmetic_mem_lem_362 t hS, core_arithmetic_mem_lem_362 t hB]
  exact T.linear_recurrence_eq_lem_956 (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem core_arithmetic_mem_lem_100 (φ : ℝ) : T.tensorPower φ (T.o.pow ι) ∈ T.L ι := tendsto_mem_lem_8 φ (T.matrix_mem_lem_52 ι)

theorem card_le_lem_38 (t φ : ℝ) : T.tensorPower t (T.tensorPower (φ - t) (T.o.pow ι)) = T.tensorPower φ (T.o.pow ι) := by
  rw [← core_arithmetic_mem_lem_94 _ _ (T.matrix_mem_lem_52 ι), add_sub_cancel]

theorem matrix_le_lem_136 {φ φ' : ℝ} (h : φ ≤ φ') : T.tensorPower φ' (T.o.pow ι) ≤ T.tensorPower φ (T.o.pow ι) := by
  rw [← card_le_lem_38 (φ' - φ) φ', sub_sub_cancel]
  exact T.polynomial_rings_le_lem_388 _ (sub_nonneg.2 h) _ (T.prop_fld_1106 ι (core_arithmetic_mem_lem_100 φ))

theorem core_arithmetic_le_of_matrix_lem_88 (φ : ℝ) (g : Matrix κ ι ℤ) : (T.tensorPower φ (T.o.pow ι)).map g ≤ T.tensorPower φ (T.o.pow κ) := by
  have h := core_arithmetic_eq_of_matrix_lem_558 φ g (T.matrix_mem_lem_52 ι) (T.matrix_mem_lem_52 κ)
  rw [sup_eq_right.2 (CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 g T.o)] at h
  exact le_sup_left.trans h.ge

theorem core_arithmetic_le_lem_2632 (φ : ℝ) (hS : S ∈ T.C ι) : T.coreArithmeticDef_804 φ S ∈ T.L ι := T.prop_fld_1992 φ S hS

theorem core_arithmetic_le_lem_3282 (φ : ℝ) (S : T.Sub ι) : S ≤ T.coreArithmeticDef_804 φ S := le_sup_left

theorem core_arithmetic_le_lem_3896 (φ : ℝ) (S : T.Sub ι) : T.tensorPower φ (T.o.pow ι) ≤ T.coreArithmeticDef_804 φ S := le_sup_right

theorem core_arithmetic_le_lem_600 (φ : ℝ) (h : S ≤ S') : T.coreArithmeticDef_804 φ S ≤ T.coreArithmeticDef_804 φ S' := sup_le_sup_right h _

theorem core_arithmetic_le_lem_3730 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.coreArithmeticDef_804 φ' S ≤ T.coreArithmeticDef_804 φ S := sup_le_sup_left (matrix_le_lem_136 h) _

theorem core_arithmetic_eq_lem_8356 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.coreArithmeticDef_804 φ (T.coreArithmeticDef_804 φ' S) = T.coreArithmeticDef_804 φ S := by
  rw [coreArithmeticDef_804, coreArithmeticDef_804, coreArithmeticDef_804, sup_assoc, sup_eq_right.2 (matrix_le_lem_136 h)]

theorem convex_measure_le_lem_918 (t φ : ℝ) (hS : S ∈ T.C ι) : T.coreArithmeticDef_804 φ (T.tensorPower t S) = T.tensorPower t (T.coreArithmeticDef_804 (φ - t) S) := T.core_arithmetic_eq_lem_20178 t φ S hS

theorem core_arithmetic_eq_of_matrix_lem_350 (φ : ℝ) (g : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.coreArithmeticDef_804 φ (S.map g) = (T.coreArithmeticDef_804 φ S).map g ⊔ T.tensorPower φ (T.o.pow κ) := by
  rw [coreArithmeticDef_804, coreArithmeticDef_804, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, sup_assoc, sup_eq_right.2 (core_arithmetic_le_of_matrix_lem_88 φ g)]

theorem core_arithmetic_prop_lem_2314 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.coreArithmeticDef_804 n S) (T.coreArithmeticDef_804 n S') := by
  rw [T.card_eq_of_matrix_lem_10 S hS S' hS']
  refine iSup_congr fun n => ?_
  rw [← T.toCoreArithmeticNs3730.matrix_linear_eq_lem_12718 (T.coreArithmeticDef_804 n S), coreArithmeticDef_804, coreArithmeticDef_804, ← sup_sup_distrib_right]

theorem core_arithmetic_eq_of_mono_lem_16 (S S' : T.Sub ι) : Monotone fun φ : ℝ => T.rel (T.coreArithmeticDef_804 φ S) (T.coreArithmeticDef_804 φ S') := fun φ φ' h => by
  have := T.toCoreArithmeticNs3730.convex_measure_le_lem_2880 (T.coreArithmeticDef_804 φ' S) (T.coreArithmeticDef_804 φ' S') (T.tensorPower φ (T.o.pow ι))
  change T.rel (T.coreArithmeticDef_804 φ (T.coreArithmeticDef_804 φ' S)) (T.coreArithmeticDef_804 φ (T.coreArithmeticDef_804 φ' S')) ≤ _ at this
  rwa [core_arithmetic_eq_lem_8356 h, core_arithmetic_eq_lem_8356 h] at this

theorem convex_measure_le_lem_3230 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.coreArithmeticDef_804 n S') : S ≤ S' := by
  refine T.strict ?_
  rw [core_arithmetic_prop_lem_2314 hS hS', ENNReal.iSup_eq_zero]
  exact fun n => T.convex_measure_eq_zero_lem_766 (sup_le (h n) (core_arithmetic_le_lem_3896 _ _))

theorem convex_measure_mem_lem_22 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.coreArithmeticDef_804 φ S = T.coreArithmeticDef_804 φ S') : S = S' :=
  le_antisymm (convex_measure_le_lem_3230 hS hS' fun n => (core_arithmetic_le_lem_3282 _ S).trans (h n).le)
    (convex_measure_le_lem_3230 hS' hS fun n => (core_arithmetic_le_lem_3282 _ S').trans (h n).ge)

end PlacedTensorLiouville.CoreArithmeticNs3168
