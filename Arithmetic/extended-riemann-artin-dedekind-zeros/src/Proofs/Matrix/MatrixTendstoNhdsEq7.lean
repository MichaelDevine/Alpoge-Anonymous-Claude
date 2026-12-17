module
public import Proofs.Matrix.MatrixSubmoduleFilterEq3
public import Proofs.Matrix.MatrixTendstoEventuallyIff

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
  suffices h : ∀ s : Finset κ, ∃ E : aux_sym_8988 R A ρ, ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit),
      E.eval U = (s.sup fun i => AuxStruct26.Sub.aux_sym_139 (fun j => v j i) ((e i).eval U)) ⊔ B.eval U from h Finset.univ
  exact fun s => Finset.induction_on s ⟨B, fun M U => by simp⟩ fun i s _ ⟨E, hE⟩ =>
    ⟨.map (Matrix.fromCols (Matrix.of fun j (_ : Unit) => v j i) 1) (matrix_lem_91 _)
        (.aux_sym_6126 (e i) E),
      fun M U => by
        rw [aux_sym_8988.eval, aux_sym_8988.eval, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78, hE, Finset.sup_insert,
          ← sup_assoc]
        rfl⟩
end aux_sym_8988

namespace aux_sym_223
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem AuxNs4482.aux_lem_392 {s : Set (T.Sub ι)} (h : T.AuxNs4482 s S) (h' : T.AuxNs4482 s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem aux_ne_lem_109 (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.aux_sym_9569 φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.aux_eq_lem_15046]
  exact aux_ne_lem_256 (T.fld_2495 φ S hS) (aux_mem_lem_1060 φ (T.aux_sym_2712 ι))

theorem tendsto_nhds_of_filter_lem_11 {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toAuxStruct318.aux_sym_7087 l A fun _ => T.aux_sym_3054 φ S) : Tendsto (fun t => T.aux_sym_3447 (A t) φ) l (𝓝 (T.aux_sym_3447 S φ)) := by
  refine (ENNReal.tendsto_toReal (aux_ne_lem_109 hS φ)).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := T.rel S (T.aux_sym_9569 φ (T.o.pow ι)))).add h)
    (fun t => T.aux_le_lem_5168 (le t) _) fun t => (T.aux_le_lem_7259 _ (T.aux_sym_3054 φ S) _).trans ?_)
  rw [aux_sym_3054, T.aux_eq_lem_15046, add_comm]

theorem of_matrix_filter_lem {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toAuxStruct318.aux_sym_7087 l (A i) fun _ => T.aux_sym_3054 φ (B i)) :
    T.toAuxStruct318.aux_sym_7087 l (fun t => AuxStruct26.Sub.aux_decl_369 v fun i => A i t) fun _ => T.aux_sym_3054 φ (AuxStruct26.Sub.aux_decl_369 v B) := by
  refine AuxStruct318.aux_sym_7087.of_finset_lem_217 (s := Finset.univ)
    (F := fun i t => AuxStruct26.Sub.aux_sym_139 (fun j => v j i) (A i t)) fun i _ => ?_
  refine (AuxStruct318.aux_sym_7087.of_tendsto_eventually_lem_3 (A := fun t => AuxStruct26.Sub.aux_sym_139 (fun j => v j i) (A i t))
    (B := fun _ => AuxStruct26.Sub.aux_sym_139 (fun j => v j i) (T.aux_sym_3054 φ (B i))) (h i) (.of_forall fun t =>
      (T.eq_of_matrix_lem_384 _ _ _).le.trans (T.aux_le_lem_9646 _ le_sup_left))).mono
    (.of_forall fun _ => le_rfl) (.of_forall fun _ => ?_)
  show AuxStruct26.Sub.aux_sym_139 (fun j => v j i) (B i ⊔ T.aux_sym_9569 φ (T.o.pow Unit)) ≤ AuxStruct26.Sub.aux_decl_369 v B ⊔ T.aux_sym_9569 φ (T.o.pow ι)
  rw [aux_eq_lem_16223, aux_lem_31648 φ (by simpa only [aux_eq_lem_16223] using (aux_mem_lem_2553 : T.o.pow Unit ∈ T.C Unit))]
  refine (AuxStruct26.Sub.of_matrix_lem_4 _ _ _).le.trans (sup_le_sup
    (Finset.le_sup (f := fun i => AuxStruct26.Sub.aux_sym_139 (fun j => v j i) (B i)) (Finset.mem_univ i)) ?_)
  refine AuxStruct26.Sub.aux_iff_lem_16.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_2056.1 hx
  exact AuxStruct26.Sub.aux_lem_614.2 fun k => (T.aux_sym_9569 φ T.o).1.smul_mem (v k i) hw

theorem aux_eq_lem_12267 (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.aux_sym_3447 (T.o.pow ι ⊓ S) φ = (T.rel S (T.aux_sym_9569 φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  set O := T.o.pow ι
  have hP : T.aux_sym_9569 φ O ≤ O := T.aux_sym_2354 φ hφ _ aux_mem_lem_2553
  have hc : S ⊓ O ⊓ (S ⊓ T.aux_sym_9569 φ O) = S ⊓ O ⊓ T.aux_sym_9569 φ O := by simp only [inf_assoc, inf_left_comm, inf_left_idem]
  have split : T.rel S (T.aux_sym_9569 φ O) = T.rel S O + T.rel (O ⊓ S) (T.aux_sym_9569 φ O) := by
    rw [← T.fld_2898 S (T.aux_sym_9569 φ O), T.rel_add (inf_le_inf_left S hP) inf_le_left, T.fld_2898,
      inf_comm O S, T.aux_eq_lem_146 hc]
  rw [aux_sym_3447, split, ENNReal.toReal_add (aux_ne_lem_189 hS) (aux_ne_lem_109 ((T.C ι).inf_mem aux_mem_lem_2553 hS) φ)]
  ring
end aux_sym_223

end aux_sym_4249
