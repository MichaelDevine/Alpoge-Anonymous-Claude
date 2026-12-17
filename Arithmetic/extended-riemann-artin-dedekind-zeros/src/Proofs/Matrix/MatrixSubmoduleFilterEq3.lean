module
public import Proofs.General.AuxModule49
public import Proofs.Matrix.MatrixEnnrealCardLe2

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_eq_lem_222 (q : R) (U : M.Sub Unit) : U.aux_sym_139 (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  show U.map _ = _
  congr 1
  ext
  simp
theorem aux_sym_9713 (U : M.Sub Unit) : U.aux_sym_139 (fun _ : Unit => 1) = U := by rw [matrix_eq_lem_222, one_smul, aux_lem_78]
theorem eq_of_matrix_lem_781 (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    aux_decl_369 v U = (U false).aux_sym_139 (fun j => v j false) ⊔ (U true).aux_sym_139 fun j => v j true := by
  simp only [aux_decl_369, Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, sup_comm]
theorem matrix_eq_lem_257 (U : M.Sub Unit) : aux_decl_369 (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [aux_decl_369] using aux_sym_9713 U
theorem eq_of_matrix_lem_54 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    aux_decl_369 (fromCols v v') (Sum.elim U U') = aux_decl_369 v U ⊔ aux_decl_369 v' U' := by
  rw [aux_decl_369, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem aux_eq_lem_11818 [DecidableEq ρ] (U : M.Sub Unit) : aux_decl_369 (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := aux_iff_lem_2056.1 hx
    refine aux_lem_614.2 fun j => ?_
    rcases eq_or_ne j i with rfl | h
    · simpa using hw
    · convert U.1.zero_mem using 1
      funext
      simp [h]
  · have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]
    exact e ▸ Submodule.sum_mem _ fun i _ =>
      Finset.le_sup (f := fun i => aux_sym_139 (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i)
        (aux_iff_lem_2056.2 ⟨x i, aux_lem_614.1 hx i, rfl⟩)
end AuxStruct26.Sub

theorem aux_sym_8988.aux_eq_lem_4536 {R : Type} [CommRing R] {A B : Type} {M : AuxStruct26.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : aux_sym_8988 R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : aux_sym_8988 R A ι) :
    ∃ e' : aux_sym_8988 R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | aux_sym_6126 _ _ ih₁ ih₂ =>
    exact ⟨.aux_sym_6126 ih₁.choose ih₂.choose, by simp only [aux_sym_8988.eval, ih₁.choose_spec, ih₂.choose_spec]⟩
  | map t ht _ ih => exact ⟨.map t ht ih.choose, by simp only [aux_sym_8988.eval, ih.choose_spec]⟩
  | aux_sym_7234 t _ _ ih₁ ih₂ =>
    exact ⟨.aux_sym_7234 t ih₁.choose ih₂.choose,
      by simp only [aux_sym_8988.eval, ih₁.choose_spec, ih₂.choose_spec]⟩

theorem aux_sym_8988.aux_sym_475 {R : Type} [CommRing R] {A : Type} {M : AuxStruct26.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : aux_sym_8988 R A Unit, e.eval U = U a ⊔ U b := by
  have aux_sym_1139 : AuxNs3403 (Matrix.fromCols (1 : Matrix Unit Unit R) (1 : Matrix Unit Unit R)) :=
    ⟨Matrix.fromRows (1 : Matrix Unit Unit R) (0 : Matrix Unit Unit R),
      fun _ _ => by simp [Matrix.fromCols_mul_fromRows]⟩
  refine ⟨.map _ aux_sym_1139
     (aux_sym_8988.aux_sym_6126 (ι := Unit) (κ := Unit) (.gen a) (.gen b)), ?_⟩
  simp only [aux_sym_8988.eval, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78]

namespace aux_sym_223
variable {T : aux_sym_223} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem aux_ne_lem_256 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  AuxStruct262.aux_ne_lem_71 (N := T.toAuxStruct262) ⟨S, hS⟩ ⟨S', hS'⟩
theorem aux_eq_lem_6490 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toAuxStruct262.aux_sym_10069 (S ⊔ S') - T.toAuxStruct262.aux_sym_10069 S' := by
  rw [AuxStruct262.aux_eq_lem_9990 (N := T.toAuxStruct262) ⟨S ⊔ S', (T.L ι).sup_mem hS hS'⟩ ⟨S', hS'⟩,
    T.toAuxStruct318.aux_eq_lem_15046, T.aux_sym_7315 le_sup_right, ENNReal.toReal_zero, sub_zero]
theorem aux_eq_lem_8624 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toAuxStruct262.aux_sym_10069 S' ≤ T.toAuxStruct262.aux_sym_10069 S) : S = S' := by
  by_contra ne
  exact not_le.2 (T.toAuxStruct262.aux_lem_13520 ι (lt_of_le_of_ne (a := (⟨S, hS⟩ : T.L ι)) (b := ⟨S', hS'⟩) le
    (ne <| congrArg Subtype.val ·))) h
theorem aux_mem_lem_2583 (φ : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_3054 φ S ∈ T.L ι := T.fld_2495 φ S hS
theorem aux_mem_lem_850 (φ : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_3054 φ S ∈ T.C ι := T.fld_1412 ι (aux_mem_lem_2583 φ hS)
theorem aux_le_lem_5036 (φ : ℝ) (S : T.Sub ι) : S ≤ T.aux_sym_3054 φ S := le_sup_left
theorem aux_le_lem_5700 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.aux_sym_3054 φ' S ≤ T.aux_sym_3054 φ S :=
  sup_le_sup_left (aux_sym_9837 h aux_mem_lem_2553) S
theorem aux_mem_lem_2742 (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toAuxStruct262.aux_sym_10069 (T.aux_sym_3054 φ S)) : S ∈ T.L ι := by
  have ho : T.o.pow ι ∈ T.L ι := T.aux_sym_2712 ι
  rw [aux_iff_lem_990 hS, T.aux_sym_3789 _ aux_mem_lem_2553 _ hS]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := T.toAuxStruct262.aux_sym_10069 (T.o.pow ι ⊔ T.aux_sym_3054 0 S) - c))
    (iSup_le fun n => ?_)
  rw [sup_assoc, T.toAuxStruct318.aux_eq_lem_15046]
  change T.rel _ (T.aux_sym_3054 n S) ≤ _
  rw [← ENNReal.ofReal_toReal (aux_ne_lem_256 ho (aux_mem_lem_2583 n hS)), aux_eq_lem_6490 ho (aux_mem_lem_2583 n hS)]
  refine ENNReal.ofReal_le_ofReal (sub_le_sub ?_ (h n))
  exact (T.toAuxStruct262.aux_lem_13520 ι).monotone (a := ⟨_, (T.L ι).sup_mem ho (aux_mem_lem_2583 n hS)⟩)
    (b := ⟨_, (T.L ι).sup_mem ho (aux_mem_lem_2583 0 hS)⟩) (sup_le_sup_left (aux_le_lem_5700 (Nat.cast_nonneg n) S) _)
end aux_sym_223

end aux_sym_4249
