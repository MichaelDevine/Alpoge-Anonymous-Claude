module

public import Proofs.General.AuxModule7
public import Proofs.General.AuxModule56
public import Proofs.Matrix.MatrixEnnrealCardLe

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
    (U i).aux_sym_139 (fun j => v j i) ≤ aux_decl_369 v U :=
  Finset.le_sup (f := fun i => (U i).aux_sym_139 fun j => v j i) (Finset.mem_univ i)

theorem aux_le_lem {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).aux_sym_139 (fun j => v j i) ≤ B) : aux_decl_369 v U ≤ B := Finset.sup_le fun i _ => h i

theorem aux_le_lem_24 (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : aux_decl_369 v U ≤ aux_decl_369 v V :=
  aux_le_lem fun i => (aux_lem_25864 _ (h i)).trans (le_of_matrix_lem_119 v V i)

theorem eq_of_matrix_lem_54 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    aux_decl_369 (Matrix.fromCols v v') U = aux_decl_369 v (fun i => U (.inl i)) ⊔ aux_decl_369 v' fun i => U (.inr i) := by
  refine le_antisymm (aux_le_lem ?_) (sup_le (aux_le_lem fun i => ?_) (aux_le_lem fun i => ?_))
  · rintro (i | i)
    · exact (le_of_matrix_lem_119 v (fun i => U (.inl i)) i).trans le_sup_left
    · exact (le_of_matrix_lem_119 v' (fun i => U (.inr i)) i).trans le_sup_right
  · exact le_of_matrix_lem_119 (Matrix.fromCols v v') U (.inl i)
  · exact le_of_matrix_lem_119 (Matrix.fromCols v v') U (.inr i)

theorem aux_le_lem_1026 (v : ρ → R) (U : M.Sub Unit) : U.aux_sym_139 v ≤ U.pow ρ := by
  have h := le_of_matrix_lem_94 (Matrix.of fun i (_ : Unit) => v i) U
  rwa [aux_eq_lem_16223] at h

theorem matrix_lem_110 [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (aux_decl_369 (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  constructor
  · intro hx j
    have h : aux_decl_369 (1 : Matrix ρ ρ R) U ≤ (U j).aux_sym_254 (matrixDef_26 R fun _ => j) := aux_le_lem fun i y hy => by
      obtain ⟨w, hw, rfl⟩ := aux_iff_lem_2056.1 hy
      rw [aux_iff_lem_77]
      by_cases e : j = i
      · subst e
        simpa only [Matrix.one_apply_eq, one_smul] using hw
      · simp only [Matrix.one_apply_ne e, zero_smul]
        exact (U j).1.zero_mem
    exact aux_iff_lem_77.1 (h hx)
  · intro h
    have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Matrix.one_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => le_of_matrix_lem_119 1 U i (aux_iff_lem_2056.2 ⟨x i, h i, rfl⟩)

theorem matrix_eq_lem_182 [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    aux_decl_369 (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = aux_decl_369 1 fun j => V ⊓ U j :=
  aux_eq_lem_16641 fun x => by
    simp only [aux_iff_lem_49, matrix_lem_110, aux_lem_614]
    exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

omit [Fintype ρ] in
theorem of_matrix_lem_78 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : matrixDef_298 v) : AuxNs3403 v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]
end PP

section Rel
variable {R : Type} [CommRing R] (M : AuxStruct318.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem aux_le_lem_7190 (A A' B : M.toAuxStruct26.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B :=
  le_self_add.trans (M.aux_le_lem_420 A A' B)

theorem sum_le_of_matrix_lem_10 (v : Matrix ρ κ R) (U : κ → M.toAuxStruct26.Sub Unit) (B : M.toAuxStruct26.Sub ρ) :
    M.rel (aux_decl_369 v U) B ≤ ∑ i, M.rel ((U i).aux_sym_139 fun j => v j i) B := by
  classical
  unfold aux_decl_369
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.aux_sym_7315 bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (aux_le_lem_7190 M _ _ _).trans (add_le_add le_rfl ih)

theorem finset_sum_eq_lem_79 {A : ℕ → M.toAuxStruct26.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.aux_eq_zero_lem_1373]
  | succ n ih =>
    have e : M.rel (A (n + 1)) (A 0) = M.rel (A (n + 1)) (A n) + M.rel (A n) (A 0) :=
      M.rel_add (h n.zero_le) (h n.le_succ)
    rw [Finset.sum_range_succ, ih, e, add_comm]
end Rel

section aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ρ : Type} [Fintype ρ]

theorem matrix_eq_lem_41 [DecidableEq ρ] (U : ρ → M.Sub Unit) : aux_sym_10033.aux_sym_3244 U = aux_decl_369 (1 : Matrix ρ ρ K) U := by
  have e : aux_sym_10033.aux_sym_3244 U = ⨅ j, (U j).aux_sym_254 (matrixDef_26 K fun _ : Unit => j) := rfl
  rw [e]
  refine le_antisymm (fun x hx => matrix_lem_110.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · exact aux_iff_lem_77.1 (iInf_le (fun j => (U j).aux_sym_254 (matrixDef_26 K fun _ : Unit => j)) j hx)
  · exact aux_iff_lem_77.2 (matrix_lem_110.1 hx j)

theorem aux_le_lem_5442 {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    aux_sym_3844.aux_sym_6360 (B ⊔ C) - aux_sym_3844.aux_sym_6360 B ≤ aux_sym_3844.aux_sym_6360 (A ⊔ C) - aux_sym_3844.aux_sym_6360 A := by
  have h₁ := AuxStruct315.aux_le_lem_9646 C h
  rwa [AuxStruct315.aux_eq_lem_12754, AuxStruct315.aux_eq_lem_12754, sup_comm C, sup_comm C] at h₁

theorem aux_le_lem_5003 (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U') {B : M.Sub ρ} (hB : U.aux_sym_139 v ≤ B) :
    aux_sym_3844.aux_sym_6360 (B ⊔ U'.aux_sym_139 v) - aux_sym_3844.aux_sym_6360 B ≤ aux_sym_3844.aux_sym_6360 U' - aux_sym_3844.aux_sym_6360 U := by
  refine (aux_le_lem_5442 hB _).trans ?_
  rw [sup_eq_right.2 (aux_lem_25864 v h), ← aux_sym_3844.aux_eq_lem_7888 (aux_lem_25864 v h), ← aux_sym_3844.aux_eq_lem_7888 h]
  exact ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 _ _) (M.toAuxStruct318.aux_le_lem_1306 _ _ _)

theorem matrix_sum_eq_lem_7 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 (1 : Matrix ρ ρ K) U) = ∑ j, aux_sym_3844.aux_sym_6360 (U j) := by
  unfold aux_decl_369
  induction (Finset.univ : Finset ρ) using Finset.induction_on with
  | empty => simp [aux_sym_3844.aux_eq_zero_lem_1398]
  | insert i s hi ih =>
    have hcol : aux_sym_3844.aux_sym_6360 (M := M) ((U i).aux_sym_139 fun j => (1 : Matrix ρ ρ K) j i) = aux_sym_3844.aux_sym_6360 (U i) := by
      have hs : matrixDef_26 K (fun _ : Unit => i) * Matrix.of (fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) = 1 := by
        ext
        simp [eq_of_matrix_lem_103]
      have := aux_sym_3844.eq_of_matrix_lem_354 (Matrix.of fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) (U i)
      rw [eq_of_matrix_lem_11 hs, inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, add_zero] at this
      exact this.symm
    have aux_sym_5181 : (s.sup fun k => (U k).aux_sym_139 fun j => (1 : Matrix ρ ρ K) j k) ≤
        (⊥ : M.Sub Unit).aux_sym_254 (matrixDef_26 K fun _ => i) := Finset.sup_le fun k hk y hy => by
      obtain ⟨w, -, rfl⟩ := aux_iff_lem_2056.1 hy
      have e : i ≠ k := fun e => hi (e ▸ hk)
      refine aux_iff_lem_77.2 (Sub.aux_sym_334.2 ?_)
      funext
      simp [Matrix.one_apply_ne e]
    have hinf : ((U i).aux_sym_139 fun j => (1 : Matrix ρ ρ K) j i) ⊓
        (s.sup fun k => (U k).aux_sym_139 fun j => (1 : Matrix ρ ρ K) j k) = ⊥ := bot_unique fun y hy => by
      obtain ⟨w, -, rfl⟩ := aux_iff_lem_2056.1 hy.1
      have h₀ := congrFun (Sub.aux_sym_334.1 (aux_iff_lem_77.1 (aux_sym_5181 hy.2))) ()
      simp only [Matrix.one_apply_eq, one_smul, Pi.zero_apply] at h₀
      refine Sub.aux_sym_334.2 ?_
      funext
      simp [h₀]
    have aux_sym_3024 := aux_sym_3844.aux_eq_lem_14465 (M := M) ((U i).aux_sym_139 fun j => (1 : Matrix ρ ρ K) j i)
      (s.sup fun k => (U k).aux_sym_139 fun j => (1 : Matrix ρ ρ K) j k)
    rw [hinf, aux_sym_3844.aux_eq_zero_lem_1398, add_zero, hcol, ih] at aux_sym_3024
    rw [Finset.sup_insert, Finset.sum_insert hi, aux_sym_3024]
end aux_sym_3844

end AuxNs2512
end aux_sym_4249
