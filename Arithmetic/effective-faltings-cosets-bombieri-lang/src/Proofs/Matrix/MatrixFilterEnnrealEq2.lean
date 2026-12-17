module

public import Proofs.Measure.MeasureMatrixTendstoDefs4
public import Proofs.Matrix.MatrixEnnrealCardLe

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs5431
open aux_sym_223
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem aux_eq_lem_4330 (t : ℝ) (hS : S ∈ T.L ι) : T.aux_sym_9569 t S = (T.shift (-t) ι ⟨S, hS⟩).1 := T.fld_178 t ⟨S, hS⟩

theorem aux_mem_lem_1060 (t : ℝ) (hS : S ∈ T.L ι) : T.aux_sym_9569 t S ∈ T.L ι := by
  rw [aux_eq_lem_4330 t hS]
  exact Subtype.prop _

theorem aux_eq_lem_969 (s t : ℝ) (hS : S ∈ T.L ι) : T.aux_sym_9569 (s + t) S = T.aux_sym_9569 s (T.aux_sym_9569 t S) := by
  rw [aux_eq_lem_4330 _ hS, aux_eq_lem_4330 t hS, T.fld_178, neg_add, T.shift_add]

theorem aux_eq_lem_1753 (hS : S ∈ T.L ι) : T.aux_sym_9569 0 S = S := by
  have h : T.shift 0 ι ⟨S, hS⟩ = ⟨S, hS⟩ := (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
  rw [aux_eq_lem_4330 _ hS, neg_zero, h]

theorem aux_le_lem_3104 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') : T.aux_sym_9569 t S ≤ T.aux_sym_9569 t S' := by
  rw [aux_eq_lem_4330 t hS, aux_eq_lem_4330 t hS']
  exact (T.shift (-t) ι).monotone (show (⟨S, hS⟩ : T.L ι) ≤ ⟨S', hS'⟩ from h)

theorem aux_eq_lem_11472 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel (T.aux_sym_9569 t S) (T.aux_sym_9569 t S') = T.rel S S' := by
  rw [aux_eq_lem_4330 t hS, aux_eq_lem_4330 t hS', T.fld_217]

theorem eq_of_matrix_lem_568 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.aux_sym_9569 t (S.map g ⊔ B) = (T.aux_sym_9569 t S).map g ⊔ T.aux_sym_9569 t B := by
  rw [aux_eq_lem_4330 t (T.matrix_fld_12 g S hS B hB), aux_eq_lem_4330 t hS, aux_eq_lem_4330 t hB]
  exact T.aux_sym_10422 (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem aux_mem_lem_162 (φ : ℝ) : T.aux_sym_9569 φ (T.o.pow ι) ∈ T.L ι := aux_mem_lem_1060 φ (T.aux_sym_2712 ι)

theorem aux_eq_lem_722 (t φ : ℝ) : T.aux_sym_9569 t (T.aux_sym_9569 (φ - t) (T.o.pow ι)) = T.aux_sym_9569 φ (T.o.pow ι) := by
  rw [← aux_eq_lem_969 _ _ (T.aux_sym_2712 ι), add_sub_cancel]

theorem aux_le_lem_5346 {φ φ' : ℝ} (h : φ ≤ φ') : T.aux_sym_9569 φ' (T.o.pow ι) ≤ T.aux_sym_9569 φ (T.o.pow ι) := by
  rw [← aux_eq_lem_722 (φ' - φ) φ', sub_sub_cancel]
  exact T.aux_sym_2354 _ (sub_nonneg.2 h) _ (T.fld_1412 ι (aux_mem_lem_162 φ))

theorem le_of_matrix_lem_178 (φ : ℝ) (g : Matrix κ ι ℤ) : (T.aux_sym_9569 φ (T.o.pow ι)).map g ≤ T.aux_sym_9569 φ (T.o.pow κ) := by
  have h := eq_of_matrix_lem_568 φ g (T.aux_sym_2712 ι) (T.aux_sym_2712 κ)
  rw [sup_eq_right.2 (AuxStruct26.Sub.le_of_matrix_lem_94 g T.o)] at h
  exact le_sup_left.trans h.ge

theorem aux_mem_lem_1058 (φ : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_3054 φ S ∈ T.L ι := T.fld_2495 φ S hS

theorem aux_le_lem_5036 (φ : ℝ) (S : T.Sub ι) : S ≤ T.aux_sym_3054 φ S := le_sup_left

theorem aux_le_lem_5947 (φ : ℝ) (S : T.Sub ι) : T.aux_sym_9569 φ (T.o.pow ι) ≤ T.aux_sym_3054 φ S := le_sup_right

theorem aux_le_lem_822 (φ : ℝ) (h : S ≤ S') : T.aux_sym_3054 φ S ≤ T.aux_sym_3054 φ S' := sup_le_sup_right h _

theorem aux_le_lem_5700 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.aux_sym_3054 φ' S ≤ T.aux_sym_3054 φ S := sup_le_sup_left (aux_le_lem_5346 h) _

theorem aux_eq_lem_5387 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.aux_sym_3054 φ (T.aux_sym_3054 φ' S) = T.aux_sym_3054 φ S := by
  rw [aux_sym_3054, aux_sym_3054, aux_sym_3054, sup_assoc, sup_eq_right.2 (aux_le_lem_5346 h)]

theorem aux_eq_lem_3501 (t φ : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_3054 φ (T.aux_sym_9569 t S) = T.aux_sym_9569 t (T.aux_sym_3054 (φ - t) S) := T.aux_sym_8679 t φ S hS

theorem eq_of_matrix_lem_344 (φ : ℝ) (g : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.aux_sym_3054 φ (S.map g) = (T.aux_sym_3054 φ S).map g ⊔ T.aux_sym_9569 φ (T.o.pow κ) := by
  rw [aux_sym_3054, aux_sym_3054, AuxStruct26.Sub.of_matrix_lem_4, sup_assoc, sup_eq_right.2 (le_of_matrix_lem_178 φ g)]

theorem i_sup_eq_lem_47 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.aux_sym_3054 n S) (T.aux_sym_3054 n S') := by
  rw [T.aux_sym_3789 S hS S' hS']
  refine iSup_congr fun n => ?_
  rw [← T.toAuxStruct318.aux_eq_lem_15046 (T.aux_sym_3054 n S), aux_sym_3054, aux_sym_3054, ← sup_sup_distrib_right]

theorem aux_mono_lem_134 (S S' : T.Sub ι) : Monotone fun φ : ℝ => T.rel (T.aux_sym_3054 φ S) (T.aux_sym_3054 φ S') := fun φ φ' h => by
  have := T.toAuxStruct318.aux_le_lem_7067 (T.aux_sym_3054 φ' S) (T.aux_sym_3054 φ' S') (T.aux_sym_9569 φ (T.o.pow ι))
  change T.rel (T.aux_sym_3054 φ (T.aux_sym_3054 φ' S)) (T.aux_sym_3054 φ (T.aux_sym_3054 φ' S')) ≤ _ at this
  rwa [aux_eq_lem_5387 h, aux_eq_lem_5387 h] at this

theorem aux_le_lem_7928 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.aux_sym_3054 n S') : S ≤ S' := by
  refine T.strict ?_
  rw [i_sup_eq_lem_47 hS hS', ENNReal.iSup_eq_zero]
  exact fun n => T.aux_sym_7315 (sup_le (h n) (aux_le_lem_5947 _ _))

theorem aux_eq_lem_378 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.aux_sym_3054 φ S = T.aux_sym_3054 φ S') : S = S' :=
  le_antisymm (aux_le_lem_7928 hS hS' fun n => (aux_le_lem_5036 _ S).trans (h n).le)
    (aux_le_lem_7928 hS' hS fun n => (aux_le_lem_5036 _ S').trans (h n).ge)

end aux_sym_4249.AuxNs5431
