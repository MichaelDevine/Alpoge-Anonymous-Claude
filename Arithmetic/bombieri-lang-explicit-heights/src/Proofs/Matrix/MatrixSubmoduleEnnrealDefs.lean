module

public import Proofs.Measure.MeasureMatrixTendstoDefs

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs4180

variable {R : Type} [CommRing R] {M : AuxStruct26.{0} R}

structure AuxNs124 (l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ) : Prop where
  mono : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → l A ≤ l B
  matrix_fld_27 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    l A = l (A ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) + l (A.map t)

namespace AuxNs124
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : AuxNs124 l) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem aux_decl_417 : l (⊥ : M.Sub ι) = 0 := by
  have := h.matrix_fld_27 (0 : Matrix ι ι R) ⊥
  rw [bot_inf_eq, AuxStruct26.Sub.eq_of_matrix_lem_14] at this
  linarith

theorem eq_of_matrix_lem_293 (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, aux_sym_47 M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have : A ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ = ⊥ := bot_unique fun x hx => hA x hx.1 hx.2
  rw [h.matrix_fld_27 t A, this, h.aux_decl_417, zero_add]

theorem aux_eq_lem_4645 (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι) (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A := by
  rw [← h.eq_of_matrix_lem_293 (aux_sym_10991 R Sum.inl) X fun x hx e => ?_]
  · exact congrArg l (AuxStruct26.Sub.ext fun y => AuxStruct26.Sub.aux_iff_lem_1537.trans (hA y).symm)
  · rw [aux_eq_lem_8387] at e
    funext k
    cases k with
    | inl i => exact congrFun e i
    | inr k => exact congrFun (hX x hx e) k

theorem aux_sym_6126 (A : M.Sub ι) (B : M.Sub κ) : l (A.aux_sym_6126 B) = l A + l B := by
  have aux_sym_5181 : ∀ x : ι ⊕ κ → M.W, x ∈ (AuxStruct26.Sub.aux_sym_254 (aux_sym_10991 R Sum.inr) (⊥ : M.Sub κ)).1 ↔ x ∘ Sum.inr = 0 :=
    fun x => AuxStruct26.Sub.aux_iff_lem_777
  rw [h.matrix_fld_27 (aux_sym_10991 R Sum.inr) (A.aux_sym_6126 B)]
  congr 1
  · refine h.aux_eq_lem_4645 _ A (fun x hx _ => (aux_sym_5181 x).1 hx.2) fun y => ⟨fun hy => ?_, ?_⟩
    · exact ⟨Sum.elim y 0, ⟨⟨hy, B.1.zero_mem⟩, (aux_sym_5181 _).2 rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx.1.1
  · refine congrArg l (AuxStruct26.Sub.ext fun y => AuxStruct26.Sub.aux_iff_lem_1537.trans ⟨?_, fun hy => ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · exact ⟨Sum.elim 0 y, ⟨A.1.zero_mem, hy⟩, rfl⟩

theorem of_matrix_lem_4 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.aux_sym_254 t) = l A + l B := by
  classical
  have hact : ∀ x : ι ⊕ κ → M.W, aux_sym_47 M.W (Matrix.fromCols t 1) x = aux_sym_47 M.W t (x ∘ Sum.inl) + x ∘ Sum.inr :=
    fun x => by rw [aux_sym_573, aux_sym_324]; rfl
  rw [← h.aux_sym_6126 A B, h.matrix_fld_27 (Matrix.fromCols t 1) (A.aux_sym_6126 B), add_comm]
  congr 1
  · refine (h.aux_eq_lem_4645 _ _ (fun x hx e => ?_) fun y => ⟨fun hy => ?_, ?_⟩).symm
    · have : aux_sym_47 M.W (Matrix.fromCols t 1) x = 0 := hx.2
      rwa [hact, e, map_zero, zero_add] at this
    · exact ⟨Sum.elim y (-aux_sym_47 M.W t y), ⟨⟨hy.1, B.1.neg_mem hy.2⟩, (hact _).trans (add_neg_cancel _)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have e : aux_sym_47 M.W t (x ∘ Sum.inl) + x ∘ Sum.inr = 0 := (hact x).symm.trans hx.2
      refine ⟨hx.1.1, AuxStruct26.Sub.iff_of_matrix_lem.2 ?_⟩
      rw [eq_neg_of_add_eq_zero_left e]
      exact B.1.neg_mem hx.1.2
  · refine congrArg l (AuxStruct26.Sub.ext fun y => Submodule.mem_sup.trans ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, aux_sym_6589, rfl⟩
      exact ⟨Sum.elim u v, ⟨hu, aux_sym_6589⟩, hact _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, hx.1, rfl⟩, _, hx.2, (hact x).symm⟩

theorem aux_lem_2791 : MatrixEnnrealNnrealStruct M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  aux_sym_7315 e := by simp only [inf_eq_left.2 e, sub_self, ENNReal.ofReal_zero]
  fld_2898 A B := by simp only [inf_left_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.2 hCB, inf_eq_right.2 hBA, inf_eq_right.2 (hCB.trans hBA)]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)), sub_add_sub_cancel]
  rel_map t A B := by
    simp only [inf_eq_right.2 (le_sup_right : B ≤ A.map t ⊔ B)]
    congr 1
    linarith [h.of_matrix_lem_4 t A B]

end AuxNs124
end aux_sym_4249.AuxNs4180
