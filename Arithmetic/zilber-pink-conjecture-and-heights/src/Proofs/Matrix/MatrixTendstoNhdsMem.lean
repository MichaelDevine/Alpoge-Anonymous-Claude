import Proofs.Matrix.MatrixTendstoNhdsNeZero

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 AuxStruct26

section Closed
variable (T : aux_sym_223) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem aux_sym_223.aux_mem_lem_1195 {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.aux_sym_254 (aux_sym_10991 ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.eq_of_matrix_lem_882 (aux_eq_lem_1272 e) (by simpa using aux_eq_lem_1272 e.symm)]
  exact T.matrix_fld_28 _ X hX

def auxDef_11945 (ι : Type) [Fintype ι] : Sublattice ((T.toAuxStruct26.aux_decl_196 n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def auxDef_12083 (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) : (T.toAuxStruct26.aux_decl_196 n).Sub ι :=
  flat.symm (T.aux_sym_9569 t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem aux_iff_lem_379 {A : (T.toAuxStruct26.aux_decl_196 n).Sub ι} : A ∈ auxDef_11945 T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem aux_lem_8693 (t : ℝ) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) : flat (auxDef_12083 T n t A) = T.aux_sym_9569 t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem aux_eq_lem_11539 (t : ℝ) (ι : Type) [Fintype ι] :
    flat (auxDef_12083 T n t ((auxDef_13149 n T.o).pow ι)) = T.aux_sym_9569 t (T.o.pow (ι × n)) := by
  rw [aux_lem_8693, aux_eq_lem_15266]

omit [DecidableEq n] [Nonempty n] in
theorem aux_le_lem_8399 (ι : Type) [Fintype ι] : auxDef_421 T.toAuxStruct262 n ι ≤ auxDef_11945 T n ι :=
  fun _ hA => T.fld_1412 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem aux_mem_lem_686 (ι : Type) [Fintype ι] : ⊥ ∈ auxDef_11945 T n ι := by
  rw [aux_iff_lem_379, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem mem_of_matrix_lem_3 (t : Matrix κ ι ℤ) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι) :
    A.map t ∈ auxDef_11945 T n κ := by
  rw [aux_iff_lem_379, aux_lem_31348]
  exact T.matrix_fld_28 _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem mem_of_matrix_lem_52 (t : Matrix κ ι ℤ) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι)
    (B : (T.toAuxStruct26.aux_decl_196 n).Sub κ) (hB : B ∈ auxDef_11945 T n κ) : A ⊓ B.aux_sym_254 t ∈ auxDef_11945 T n ι := by
  rw [aux_iff_lem_379, OrderIso.map_inf, eq_of_matrix_lem_597]
  exact T.aux_sym_1331 _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem aux_mem_lem_415 (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι) (B : (T.toAuxStruct26.aux_decl_196 n).Sub κ)
    (hB : B ∈ auxDef_11945 T n κ) : A.aux_sym_6126 B ∈ auxDef_11945 T n (ι ⊕ κ) := by
  rw [aux_iff_lem_379, aux_eq_lem_1066]
  exact aux_sym_223.aux_mem_lem_1195 T _ (T.fld_1739 _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem aux_mem_lem_1464 (t : ℝ) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι) :
    auxDef_12083 T n t A ∈ auxDef_11945 T n ι := by
  rw [aux_iff_lem_379, aux_lem_8693]
  exact T.aux_sym_7336 t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem aux_eq_lem_10845 (t : ℝ) (A : auxDef_421 T.toAuxStruct262 n ι) :
    auxDef_12083 T n t A.1 = (auxDef_10719 T.toAuxStruct262 n (-t) ι A).1 := flat.injective <| by
  rw [aux_lem_8693, aux_eq_lem_8105]
  exact T.fld_178 t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem aux_le_lem_5131 (t : ℝ) (ht : 0 ≤ t) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι) :
    auxDef_12083 T n t A ≤ A := by
  rw [← flat.le_iff_le, aux_lem_8693]
  exact T.aux_sym_2354 t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem aux_lem_14014 (t φ : ℝ) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι) :
    auxDef_12083 T n t A ⊔ auxDef_12083 T n φ ((auxDef_13149 n T.o).pow ι) =
      auxDef_12083 T n t (A ⊔ auxDef_12083 T n (φ - t) ((auxDef_13149 n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, aux_lem_8693, aux_eq_lem_11539, aux_lem_8693, OrderIso.map_sup, aux_eq_lem_11539]
  exact T.aux_sym_8679 t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem aux_mem_lem_2457 (φ : ℝ) (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι) :
    A ⊔ auxDef_12083 T n φ ((auxDef_13149 n T.o).pow ι) ∈ auxDef_421 T.toAuxStruct262 n ι := by
  rw [aux_iff_lem_961, OrderIso.map_sup, aux_eq_lem_11539]
  exact T.fld_2495 φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem i_sup_eq_lem_35 (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_11945 T n ι) (B : (T.toAuxStruct26.aux_decl_196 n).Sub ι)
    (hB : B ∈ auxDef_11945 T n ι) : ennrealNnrealCardDef T.toAuxStruct328 n A B = ⨆ φ : ℕ, ennrealNnrealCardDef T.toAuxStruct328 n
      (A ⊔ B ⊔ auxDef_12083 T n φ ((auxDef_13149 n T.o).pow ι)) (B ⊔ auxDef_12083 T n φ ((auxDef_13149 n T.o).pow ι)) := by
  simp only [ennrealNnrealCardDef, OrderIso.map_sup, aux_eq_lem_11539]
  rw [← ENNReal.iSup_div, T.aux_sym_3789 _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem aux_eq_lem_419 (A : ℕ → (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : ∀ k, A k ∈ auxDef_421 T.toAuxStruct262 n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ auxDef_12083 T n k ((auxDef_13149 n T.o).pow ι)) :
    ∃ B ∈ auxDef_11945 T n ι, ∀ k : ℕ, B ⊔ auxDef_12083 T n k ((auxDef_13149 n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, aux_eq_lem_11539]
  refine ⟨flat.symm B, by rw [aux_iff_lem_379, OrderIso.apply_symm_apply]; exact hB, fun k => flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, aux_eq_lem_11539]
  exact hk k

omit [DecidableEq n] in
theorem tendsto_nhds_lem_206 (A : (T.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_421 T.toAuxStruct262 n ι) :
    Tendsto (fun φ : ℝ => ennrealNnrealCardDef T.toAuxStruct328 n A (auxDef_12083 T n (-φ) ((auxDef_13149 n T.o).pow ι)) +
      ennrealNnrealCardDef T.toAuxStruct328 n (auxDef_12083 T n φ ((auxDef_13149 n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [ennrealNnrealCardDef, aux_eq_lem_11539, ← ENNReal.add_div]
  exact (tendsto_nhds_of_filter_lem_7 (n := n)).2 (T.tails _ hA)

def aux_sym_223.aux_decl_196 : aux_sym_223 where
  toAuxStruct262 := AuxStruct262.aux_decl_196 T.toAuxStruct262 n
  C := auxDef_11945 T n
  fld_1412 := aux_le_lem_8399 T n
  bot_mem' := aux_mem_lem_686 T n
  matrix_fld_28 := fun {_ _} [_] [_] t A hA => mem_of_matrix_lem_3 T n t A hA
  aux_sym_1331 := fun {_ _} [_] [_] t A hA B hB => mem_of_matrix_lem_52 T n t A hA B hB
  fld_1739 := fun {_ _} [_] [_] A hA B hB => aux_mem_lem_415 T n A hA B hB
  aux_sym_9569 := auxDef_12083 T n
  aux_sym_7336 := fun t {_} [_] A hA => aux_mem_lem_1464 T n t A hA
  fld_178 := fun t {_} [_] A => aux_eq_lem_10845 T n t A
  aux_sym_2354 := fun t ht {_} [_] A hA => aux_le_lem_5131 T n t ht A hA
  aux_sym_8679 := fun t φ {_} [_] A hA => aux_lem_14014 T n t φ A hA
  fld_2495 := fun φ {_} [_] A hA => aux_mem_lem_2457 T n φ A hA
  aux_sym_3789 := fun {_} [_] A hA B hB => i_sup_eq_lem_35 T n A hA B hB
  limit := fun {_} [_] A hA h => aux_eq_lem_419 T n A hA h
  tails := fun {_} [_] A hA => tendsto_nhds_lem_206 T n A hA

def aux_sym_223.comapDef_11 : AuxNs1018 T (aux_sym_223.aux_decl_196 T n) n where
  e _ _ := flat
  map t S := by rw [eq_of_matrix_lem_142]; exact aux_lem_31348 t S
  comap t S := by rw [eq_of_matrix_lem_142]; exact eq_of_matrix_lem_597 t S
  rel S S' := ennreal_nnreal_eq_lem_3 _
  o ι _ := aux_eq_lem_15266 ι
  mem _ := Iff.rfl
  aux_sym_9569 t _ _ S := aux_lem_8693 T n t S
end Closed

theorem aux_lem_16431 : auxDef_9308 := fun T n _ _ _ => ⟨aux_sym_223.aux_decl_196 T n, ⟨aux_sym_223.comapDef_11 T n⟩⟩

end aux_sym_5167.aux_sym_10058
