module

public import Proofs.General.AuxModule7
public import Proofs.General.AuxModule56
public import Proofs.Matrix.MatrixEnnrealCardLe2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2512
universe u
open AuxStruct26 AuxStruct26.Sub

section PP
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem le_of_matrix_lem_119 (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).aux_sym_139 (fun j => v j i) ≤ aux_decl_369 v U := by
  exact Finset.le_sup (f := fun i => (U i).aux_sym_139 fun j => v j i) (Finset.mem_univ i)
theorem aux_le_lem {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).aux_sym_139 (fun j => v j i) ≤ B) : aux_decl_369 v U ≤ B := by
  exact Finset.sup_le fun i _ => h i
theorem aux_le_lem_24 (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) :
    aux_decl_369 v U ≤ aux_decl_369 v V := by
  exact aux_le_lem fun i => (aux_lem_25864 _ (h i)).trans (le_of_matrix_lem_119 v V i)
theorem eq_of_matrix_lem_54 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    aux_decl_369 (Matrix.fromCols v v') U = aux_decl_369 v (fun i => U (.inl i)) ⊔ aux_decl_369 v' fun i => U (.inr i) := by
  refine le_antisymm (aux_le_lem ?_)
    (sup_le (aux_le_lem fun i => le_of_matrix_lem_119 (Matrix.fromCols v v') U (.inl i))
      (aux_le_lem fun i => le_of_matrix_lem_119 (Matrix.fromCols v v') U (.inr i)))
  rintro (i | i)
  · simp only [Matrix.fromCols_apply_inl]
    exact le_sup_of_le_left (le_of_matrix_lem_119 v (fun i => U (.inl i)) i)
  · simp only [Matrix.fromCols_apply_inr]
    exact le_sup_of_le_right (le_of_matrix_lem_119 v' (fun i => U (.inr i)) i)
theorem aux_le_lem_1026 (v : ρ → R) (U : M.Sub Unit) : U.aux_sym_139 v ≤ U.pow ρ := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_2056.1 hx
  exact AuxStruct26.Sub.aux_lem_614.2 fun i => U.1.smul_mem (v i) hw
theorem matrix_lem_110 [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (aux_decl_369 (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [AuxStruct26.Sub.eq_of_matrix_lem_548]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    convert AuxStruct26.Sub.aux_sym_46.1 hy j using 1
    funext ⟨⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
  · intro h
    refine ⟨fun p => x p.2, AuxStruct26.Sub.aux_sym_46.2 fun j => h j, funext fun j => ?_⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
theorem matrix_eq_lem_182 [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    aux_decl_369 (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = aux_decl_369 1 fun j => V ⊓ U j := by
  apply Subtype.ext
  ext x
  simp only [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, matrix_lem_110, AuxStruct26.Sub.aux_lem_614]
  exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩
omit [Fintype ρ] in
theorem of_matrix_lem_78 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : matrixDef_298 v) : AuxNs3403 v := by
  classical
  choose f hf using h
  refine ⟨Matrix.of fun i j => if i = f j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hf] <;> split_ifs <;> rfl
end PP

section Rel
variable {R : Type} [CommRing R] (M : AuxStruct318.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem aux_le_lem_7190 (A A' B : M.toAuxStruct26.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  calc M.rel (A ⊔ A') B ≤ M.rel (A ⊔ A') (B ⊔ A') + M.rel (B ⊔ A') B := M.aux_le_lem_7259 _ _ _
    _ ≤ M.rel A B + M.rel A' B :=
      add_le_add (M.aux_le_lem_7067 A B A') (by simpa [sup_comm] using M.aux_le_lem_7067 A' B B)
theorem sum_le_of_matrix_lem_10 (v : Matrix ρ κ R) (U : κ → M.toAuxStruct26.Sub Unit) (B : M.toAuxStruct26.Sub ρ) :
    M.rel (aux_decl_369 v U) B ≤ ∑ i, M.rel ((U i).aux_sym_139 fun j => v j i) B := by
  classical
  suffices H : ∀ s : Finset κ, M.rel (s.sup fun i => (U i).aux_sym_139 fun j => v j i) B ≤
      ∑ i ∈ s, M.rel ((U i).aux_sym_139 fun j => v j i) B from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (M.aux_sym_7315 (bot_le : ⊥ ≤ B)).le
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (aux_le_lem_7190 M _ _ B).trans (add_le_add le_rfl ih)
theorem finset_sum_eq_lem_79 {A : ℕ → M.toAuxStruct26.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.aux_sym_7315 le_rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, M.rel_add (h (Nat.zero_le n)) (h (Nat.le_succ n)), add_comm]
end Rel

section aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ρ : Type} [Fintype ρ]

theorem matrix_eq_lem_41 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    aux_sym_10033.aux_sym_3244 U = aux_decl_369 (1 : Matrix ρ ρ K) U := by
  refine le_antisymm (fun x hx => matrix_lem_110.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · have hj := AuxStruct26.Sub.iff_of_matrix_lem.1 ((iInf_le _ j : aux_sym_10033.aux_sym_3244 U ≤ _) hx)
    convert hj using 1
    funext ⟨⟩
    show _ = ∑ i : ρ, _
    simp
  · refine AuxStruct26.Sub.iff_of_matrix_lem.2 ?_
    convert (matrix_lem_110.1 hx) j using 1
    funext ⟨⟩
    show (∑ i : ρ, _) = _
    simp
theorem aux_le_lem_5442 {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    aux_sym_3844.aux_sym_6360 (B ⊔ C) - aux_sym_3844.aux_sym_6360 B ≤ aux_sym_3844.aux_sym_6360 (A ⊔ C) - aux_sym_3844.aux_sym_6360 A := by
  have h1 := aux_sym_3844.aux_eq_lem_14465 B C
  have h2 := aux_sym_3844.aux_eq_lem_14465 A C
  have h3 := aux_sym_3844.aux_sym_4351.monotone (inf_le_inf_right C h)
  linarith
theorem aux_le_lem_5003 (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U')
    {B : M.Sub ρ} (hB : U.aux_sym_139 v ≤ B) :
    aux_sym_3844.aux_sym_6360 (B ⊔ U'.aux_sym_139 v) - aux_sym_3844.aux_sym_6360 B ≤ aux_sym_3844.aux_sym_6360 U' - aux_sym_3844.aux_sym_6360 U := by
  have h1 := aux_le_lem_5442 hB (U'.aux_sym_139 v)
  rw [sup_eq_right.2 (aux_lem_25864 v h)] at h1
  have h2 : aux_sym_3844.aux_sym_6360 U = aux_sym_3844.aux_sym_6360 (U.aux_sym_139 v) +
      aux_sym_3844.aux_sym_6360 (U ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.of fun i (_ : Unit) => v i) ⊥) := aux_sym_3844.eq_of_matrix_lem_354 _ U
  have h3 : aux_sym_3844.aux_sym_6360 U' = aux_sym_3844.aux_sym_6360 (U'.aux_sym_139 v) +
      aux_sym_3844.aux_sym_6360 (U' ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.of fun i (_ : Unit) => v i) ⊥) := aux_sym_3844.eq_of_matrix_lem_354 _ U'
  have h4 := aux_sym_3844.aux_sym_4351.monotone
    (inf_le_inf_right (AuxStruct26.Sub.aux_sym_254 (Matrix.of fun i (_ : Unit) => v i) (⊥ : M.Sub ρ)) h)
  linarith
theorem matrix_sum_eq_lem_7 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 (1 : Matrix ρ ρ K) U) = ∑ j, aux_sym_3844.aux_sym_6360 (U j) := by
  have e : aux_decl_369 (1 : Matrix ρ ρ K) U =
      (AuxStruct26.Sub.aux_decl_151 U).map (fun j (p : Unit × ρ) => (1 : Matrix ρ ρ K) j p.2) :=
    AuxStruct26.Sub.eq_of_matrix_lem_548 1 U
  have hp : (aux_decl_369 (1 : Matrix ρ ρ K) U).map
      (Matrix.of fun (p : Unit × ρ) j => (1 : Matrix ρ ρ K) p.2 j) = AuxStruct26.Sub.aux_decl_151 U := by
    rw [e]
    refine (AuxStruct26.Sub.aux_eq_lem_195 _ _ _).trans ?_
    convert AuxStruct26.Sub.aux_lem_78 (AuxStruct26.Sub.aux_decl_151 U) using 2
    ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    show (∑ k : ρ, _) = _
    simp [Matrix.one_apply]
  rw [← aux_sym_3844.sum_eq_lem_443 U]
  refine le_antisymm ?_ ?_
  · rw [e]
    exact aux_sym_3844.le_of_matrix_lem_64 _ _
  · rw [← hp]
    exact aux_sym_3844.le_of_matrix_lem_64 _ _
end aux_sym_3844

end AuxNs2512
end aux_sym_4249
