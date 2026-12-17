module

public import Proofs.General.AuxModule49
public import Proofs.Matrix.MatrixEnnrealCardLe

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_eq_lem_222 (q : R) (U : M.Sub Unit) : U.aux_sym_139 (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  rw [aux_sym_139]
  congr 1
  ext
  simp
theorem aux_sym_9713 (U : M.Sub Unit) : U.aux_sym_139 (fun _ : Unit => 1) = U := by rw [matrix_eq_lem_222, one_smul, aux_lem_78]
theorem eq_of_matrix_lem_781 (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    aux_decl_369 v U = (U false).aux_sym_139 (fun j => v j false) ⊔ (U true).aux_sym_139 fun j => v j true := by
  simp [aux_decl_369, sup_comm]
theorem matrix_eq_lem_257 (U : M.Sub Unit) : aux_decl_369 (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [aux_decl_369] using aux_sym_9713 U
theorem eq_of_matrix_lem_54 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    aux_decl_369 (fromCols v v') (Sum.elim U U') = aux_decl_369 v U ⊔ aux_decl_369 v' U' := by
  simp only [aux_decl_369, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem aux_eq_lem_11818 [DecidableEq ρ] (U : M.Sub Unit) : aux_decl_369 (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · exact (aux_lem_91 _ (aux_eq_lem_16223 U).ge).trans (le_of_matrix_lem_94 _ U)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine (Finset.le_sup (f := fun i => aux_sym_139 (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i) :) ?_
    refine aux_iff_lem_2056.2 ⟨x i, aux_lem_614.1 hx i, funext fun j => ?_⟩
    simp [one_apply, Pi.single_apply]
end AuxStruct26.Sub

theorem aux_sym_8988.aux_eq_lem_4536 {R : Type} [CommRing R] {A B : Type} {M : AuxStruct26.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : aux_sym_8988 R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : aux_sym_8988 R A ι) :
    ∃ e' : aux_sym_8988 R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | aux_sym_6126 _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.aux_sym_6126 b, by simp only [aux_sym_8988.eval, ha, hb]⟩
  | map t ht _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a.map t ht, by simp only [aux_sym_8988.eval, ha]⟩
  | aux_sym_7234 t _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.aux_sym_7234 t b, by simp only [aux_sym_8988.eval, ha, hb]⟩

theorem aux_sym_8988.aux_sym_475 {R : Type} [CommRing R] {A : Type} {M : AuxStruct26.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : aux_sym_8988 R A Unit, e.eval U = U a ⊔ U b := by
  refine ⟨((aux_sym_8988.gen a).aux_sym_6126 (.gen b)).map (fromCols 1 1) ⟨fromRows 1 0, fun _ _ => ?_⟩, ?_⟩
  · simp [fromCols_mul_fromRows]
  · simp only [aux_sym_8988.eval, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78]

namespace aux_sym_223
variable {T : aux_sym_223} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem aux_ne_lem_256 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.aux_le_lem_7259 S _ S')

theorem aux_eq_lem_6490 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toAuxStruct262.aux_sym_10069 (S ⊔ S') - T.toAuxStruct262.aux_sym_10069 S' := by
  rw [← aux_eq_lem_10697 ((T.L ι).sup_mem hS hS') hS', aux_sym_204, T.aux_eq_lem_15046, T.aux_sym_7315 le_sup_right]
  simp

theorem aux_eq_lem_8624 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toAuxStruct262.aux_sym_10069 S' ≤ T.toAuxStruct262.aux_sym_10069 S) : S = S' := by
  by_contra aux_sym_8036
  exact (T.toAuxStruct262.aux_lem_13520 ι (show (⟨S, hS⟩ : T.L ι) < ⟨S', hS'⟩ from le.lt_of_ne aux_sym_8036)).not_ge h

theorem aux_mem_lem_2583 (φ : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_3054 φ S ∈ T.L ι := T.fld_2495 φ S hS
theorem aux_mem_lem_850 (φ : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_3054 φ S ∈ T.C ι := T.fld_1412 ι (aux_mem_lem_2583 φ hS)
theorem aux_le_lem_5036 (φ : ℝ) (S : T.Sub ι) : S ≤ T.aux_sym_3054 φ S := le_sup_left
theorem aux_le_lem_5700 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.aux_sym_3054 φ' S ≤ T.aux_sym_3054 φ S :=
  sup_le_sup_left (aux_sym_9837 h aux_mem_lem_2553) S

theorem aux_mem_lem_2742 (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toAuxStruct262.aux_sym_10069 (T.aux_sym_3054 φ S)) : S ∈ T.L ι := by
  rw [aux_iff_lem_990 hS, T.aux_sym_3789 _ aux_mem_lem_2553 S hS]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (T.toAuxStruct262.aux_sym_10069 (T.aux_sym_3054 0 S) - c)) ENNReal.ofReal_ne_top
    (iSup_le fun φ => ?_)
  have le : T.aux_sym_3054 φ S ≤ T.aux_sym_3054 0 S := aux_le_lem_5700 φ.cast_nonneg S
  have e : T.o.pow ι ⊔ S ⊔ T.aux_sym_9569 φ (T.o.pow ι) ≤ T.aux_sym_3054 0 S :=
    sup_le (sup_le (le_sup_of_le_right (aux_eq_lem_845 aux_mem_lem_2553).ge) le_sup_left) (le_sup_right.trans le)
  refine (T.aux_le_lem_5168 e _).trans ?_
  have h₀ := aux_mem_lem_2583 0 hS
  have h₁ := aux_mem_lem_2583 φ hS
  refine (ENNReal.le_ofReal_iff_toReal_le (aux_ne_lem_256 h₀ h₁) (sub_nonneg.2 (h 0))).2 ?_
  refine (aux_eq_lem_6490 h₀ h₁).trans_le ?_
  rw [sup_eq_left.2 le]
  linarith [h φ]
end aux_sym_223

end aux_sym_4249
