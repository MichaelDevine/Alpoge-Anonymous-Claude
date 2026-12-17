module

public import Proofs.Measure.MeasureMatrixTendstoDefs7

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
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : AuxNs124 l)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem aux_decl_417 : l (⊥ : M.Sub ι) = 0 := by
  simpa using h.matrix_fld_27 (0 : Matrix ι ι R) (⊥ : M.Sub ι)

theorem eq_of_matrix_lem_293 (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, aux_sym_47 M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have e : A ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ = ⊥ := le_bot_iff.1 <| AuxStruct26.Sub.aux_iff_lem_16.2 fun x hx => by
    simp at hx ⊢
    exact hA x hx.1 hx.2
  rw [h.matrix_fld_27 t A, e, h.aux_decl_417, zero_add]

private theorem aux_eq_lem_16639 {ι' : Type} [Fintype ι'] (f : ι → ι') (X : M.Sub ι') (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ f = 0 → x = 0) (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ f = y) :
    l X = l A := by
  rw [show A = X.map (aux_sym_10991 R f) from AuxStruct26.Sub.ext fun y => by rw [hA, AuxStruct26.Sub.aux_iff_lem_1537]]
  exact (h.eq_of_matrix_lem_293 _ X fun x hx h0 => hX x hx (by rwa [aux_eq_lem_8387] at h0)).symm

theorem aux_eq_lem_4645 (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A :=
  h.aux_eq_lem_16639 _ X A (fun x hx h0 => by
    ext (i | k)
    exacts [congrFun h0 i, congrFun (hX x hx h0) k]) hA

theorem aux_sym_6126 (A : M.Sub ι) (B : M.Sub κ) : l (A.aux_sym_6126 B) = l A + l B := by
  rw [h.matrix_fld_27 (aux_sym_10991 R Sum.inl), add_comm, show (A.aux_sym_6126 B).map (aux_sym_10991 R Sum.inl) = A from
    AuxStruct26.Sub.ext fun y => AuxStruct26.Sub.aux_iff_lem_1537.trans ⟨fun ⟨x, hx, hy⟩ => hy ▸ (AuxStruct26.Sub.aux_iff_lem_1132.1 hx).1,
      fun hy => ⟨Sum.elim y 0, AuxStruct26.Sub.aux_iff_lem_1132.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩]
  congr 1
  refine h.aux_eq_lem_16639 Sum.inr _ B (fun x hx h0 => ?_) fun y => ?_ <;>
    simp [AuxStruct26.Sub.aux_iff_lem_1132] at *
  · ext (i | k)
    exacts [congrFun hx.2 i, congrFun h0 k]
  · exact ⟨fun hy => ⟨Sum.elim 0 y, ⟨⟨A.1.zero_mem, hy⟩, rfl⟩, rfl⟩,
      fun ⟨x, hx, hy⟩ => hy ▸ hx.1.2⟩

theorem of_matrix_lem_4 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.aux_sym_254 t) = l A + l B := by
  classical
  have hI : (A.aux_sym_6126 B).map (Matrix.fromCols t 1) = A.map t ⊔ B := by
    ext y
    simp [Submodule.mem_sup, AuxStruct26.Sub.aux_iff_lem_1132, aux_sym_573]
    exact ⟨fun ⟨x, ⟨ha, hb⟩, e⟩ => ⟨_, ha, _, hb, e⟩,
      fun ⟨a, ha, b, hb, e⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, e⟩⟩
  have hK : l (A.aux_sym_6126 B ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols t 1) ⊥) = l (A ⊓ B.aux_sym_254 t) := by
    refine h.aux_eq_lem_4645 _ _ (fun x hx h0 => ?_) fun y => ?_ <;>
      simp [AuxStruct26.Sub.aux_iff_lem_1132, aux_sym_573, Function.comp_def] at *
    · simpa [h0] using hx.2
    · refine ⟨fun ⟨ha, hb⟩ => ⟨Sum.elim y (-aux_sym_47 M.W t y), ⟨⟨ha, B.1.neg_mem hb⟩,
        add_neg_cancel _⟩, rfl⟩, fun ⟨x, ⟨⟨ha, hb⟩, hx⟩, e⟩ =>
          e ▸ ⟨ha, eq_neg_of_add_eq_zero_left hx ▸ B.1.neg_mem hb⟩⟩
  linarith [hI ▸ hK ▸ h.matrix_fld_27 (Matrix.fromCols t 1) (A.aux_sym_6126 B), h.aux_sym_6126 A B]

theorem aux_lem_2791 : MatrixEnnrealNnrealStruct M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  aux_sym_7315 hAB := by simp [inf_eq_left.2 hAB]
  fld_2898 A B := by rw [inf_left_idem]
  rel_add hCB hBA := by
    rw [inf_eq_right.2 (hCB.trans hBA), inf_eq_right.2 hBA, inf_eq_right.2 hCB,
      ← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)),
      sub_add_sub_cancel]
  rel_map t A B := by
    rw [inf_eq_right.2 le_sup_right]
    congr 1
    linarith [h.of_matrix_lem_4 t A B]

end AuxNs124
end aux_sym_4249.AuxNs4180
