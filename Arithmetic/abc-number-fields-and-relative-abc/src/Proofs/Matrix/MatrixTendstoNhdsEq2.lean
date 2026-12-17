module

public import Proofs.Matrix.MatrixSubmoduleFilterEq
public import Proofs.Matrix.MatrixEventuallyFilterIff

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_8988
variable {R : Type} [CommRing R] {A : Type}

theorem eval_eq_of_matrix_lem {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (e : κ → aux_sym_8988 R A Unit)
    (B : aux_sym_8988 R A ρ) : ∃ E : aux_sym_8988 R A ρ, ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit),
      E.eval U = AuxStruct26.Sub.aux_decl_369 v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  unfold AuxStruct26.Sub.aux_decl_369
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨B, fun M U => by simp⟩
  | insert i s _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨((e i).aux_sym_6126 E).map (fromCols (of fun j _ => v j i) 1) (matrix_lem_91 _), fun M U => ?_⟩
    simp only [aux_sym_8988.eval]
    rw [AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78, hE, Finset.sup_insert, sup_assoc]
    rfl
end aux_sym_8988

namespace aux_sym_223
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem AuxNs4482.aux_lem_392 {s : Set (T.Sub ι)} (h : T.AuxNs4482 s S) (h' : T.AuxNs4482 s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem aux_ne_lem_109 (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.aux_sym_9569 φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.aux_eq_lem_15046]
  exact aux_ne_lem_256 (aux_mem_lem_2583 φ hS) (aux_mem_lem_1060 φ (T.aux_sym_2712 ι))

theorem tendsto_nhds_of_filter_lem_11 {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toAuxStruct318.aux_sym_7087 l A fun _ => T.aux_sym_3054 φ S) : Tendsto (fun t => T.aux_sym_3447 (A t) φ) l (𝓝 (T.aux_sym_3447 S φ)) := by
  refine (ENNReal.tendsto_toReal (aux_ne_lem_109 hS φ)).comp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add_const (T.rel S (T.aux_sym_9569 φ (T.o.pow ι))) h) (fun t => T.aux_le_lem_5168 (le t) _)
    fun t => (T.aux_le_lem_7259 _ (T.aux_sym_3054 φ S) _).trans_eq ?_
  rw [aux_sym_3054, T.aux_eq_lem_15046]

theorem of_matrix_filter_lem {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toAuxStruct318.aux_sym_7087 l (A i) fun _ => T.aux_sym_3054 φ (B i)) :
    T.toAuxStruct318.aux_sym_7087 l (fun t => AuxStruct26.Sub.aux_decl_369 v fun i => A i t) fun _ => T.aux_sym_3054 φ (AuxStruct26.Sub.aux_decl_369 v B) := by
  refine AuxStruct318.aux_sym_7087.of_finset_lem_217 fun i hi => .of_tendsto_eventually_lem_3 (h i) (.of_forall fun t => ?_)
  refine le_trans (T.aux_le_lem_9646 _ ?_) (T.aux_le_lem_1306 (of fun j _ => v j i) _ _)
  rw [aux_sym_3054, AuxStruct26.Sub.of_matrix_lem_4, ← aux_sym_10593 φ _ aux_mem_lem_2553]
  exact sup_le_sup (Finset.le_sup (f := fun i => AuxStruct26.Sub.aux_sym_139 (fun j => v j i) (B i)) hi)
    ((aux_sym_4375 φ (T.matrix_fld_28 _ _ aux_mem_lem_2553) aux_mem_lem_2553).2 (AuxStruct26.Sub.le_of_matrix_lem_94 _ _))

theorem aux_eq_lem_12267 (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.aux_sym_3447 (T.o.pow ι ⊓ S) φ = (T.rel S (T.aux_sym_9569 φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  have le : T.aux_sym_9569 φ (T.o.pow ι) ≤ T.o.pow ι := T.aux_sym_2354 φ hφ _ aux_mem_lem_2553
  have e := T.rel_add (inf_le_inf_left S le) (inf_le_left : S ⊓ T.o.pow ι ≤ S)
  have e' : T.rel (S ⊓ T.o.pow ι) (S ⊓ T.aux_sym_9569 φ (T.o.pow ι)) = T.rel (T.o.pow ι ⊓ S) (T.aux_sym_9569 φ (T.o.pow ι)) := by
    rw [inf_comm S (T.o.pow ι)]
    exact T.aux_eq_lem_146 (by rw [← inf_assoc, inf_assoc _ S S, inf_idem])
  rw [T.fld_2898, T.fld_2898, e'] at e
  rw [e, ENNReal.toReal_add (aux_ne_lem_189 hS) (aux_ne_lem_109 ((T.C ι).inf_mem aux_mem_lem_2553 hS) φ), add_sub_cancel_left,
    aux_sym_3447]
end aux_sym_223

end aux_sym_4249
