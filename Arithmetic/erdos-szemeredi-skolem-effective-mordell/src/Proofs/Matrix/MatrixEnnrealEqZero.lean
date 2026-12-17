module

public import Proofs.Measure.MeasureMatrixTendsto9
public import Proofs.Matrix.MatrixLinearMapRingHom11

@[expose] public section

open scoped ENNReal
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct318
variable {R : Type} [CommRing R] (M : AuxStruct318.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open AuxStruct26 AuxStruct26.Sub

theorem aux_eq_zero_lem_1373 (A : M.toAuxStruct26.Sub ι) : M.rel A A = 0 := M.aux_sym_7315 le_rfl
theorem aux_eq_lem_15046 (A B : M.toAuxStruct26.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.aux_lem_78, aux_lem_27450] using M.rel_map 1 A B
theorem aux_eq_lem_3497 (A B : M.toAuxStruct26.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by rw [sup_comm, aux_eq_lem_15046]
theorem aux_eq_lem_146 {A B B' : M.toAuxStruct26.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.fld_2898, h, M.fld_2898]
theorem aux_le_lem_5168 {A A' : M.toAuxStruct26.Sub ι} (h : A ≤ A') (B : M.toAuxStruct26.Sub ι) : M.rel A B ≤ M.rel A' B := by
  simpa [M.aux_sym_7315 h] using M.aux_le_lem_7259 A A' B
theorem aux_le_lem_9646 (A : M.toAuxStruct26.Sub ι) {B B' : M.toAuxStruct26.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  simpa [M.aux_sym_7315 h] using M.aux_le_lem_7259 A B B'
theorem eq_of_matrix_lem_12 (t : Matrix κ ι R) (A : M.toAuxStruct26.Sub ι) (B : M.toAuxStruct26.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.aux_sym_254 t) := by rw [← M.rel_map, aux_eq_lem_15046]
theorem eq_of_matrix_lem_384 (t : Matrix κ ι R) (A B : M.toAuxStruct26.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ aux_sym_254 t ⊥) := by rw [eq_of_matrix_lem_12, aux_eq_lem_126]
theorem eq_of_matrix_lem_687 (t : Matrix κ ι R) {A B : M.toAuxStruct26.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ aux_sym_254 t ⊥) := by
  rw [eq_of_matrix_lem_384, ← M.fld_2898, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm A]
theorem eq_of_matrix_lem_835 (t : Matrix κ ι R) {A B : M.toAuxStruct26.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ aux_sym_254 t ⊥) B := by
  rw [M.eq_of_matrix_lem_687 t h, M.rel_add (le_sup_left : B ≤ B ⊔ A ⊓ aux_sym_254 t ⊥) (sup_le h inf_le_left),
    aux_eq_lem_3497]
theorem eq_of_matrix_lem_661 (t : Matrix κ ι R) {A B : M.toAuxStruct26.Sub ι} (h : (A ⊔ B) ⊓ aux_sym_254 t ⊥ = ⊥) :
    M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [← aux_eq_lem_15046, ← Sub.of_matrix_lem_4, M.eq_of_matrix_lem_687 t le_sup_right, h, sup_bot_eq, aux_eq_lem_15046]
theorem of_matrix_lem_44 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toAuxStruct26.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B :=
  M.eq_of_matrix_lem_661 t (by rw [eq_of_matrix_lem_11 h, inf_bot_eq])
theorem aux_eq_lem_368 (A B : M.toAuxStruct26.Sub ι) (A' B' : M.toAuxStruct26.Sub κ) :
    M.rel (A.aux_sym_6126 A') (B.aux_sym_6126 B') = M.rel A B + M.rel A' B' := by
  have hl : ∀ (X : M.toAuxStruct26.Sub ι) (X' : M.toAuxStruct26.Sub κ), (X.aux_sym_6126 X').map (matrixDef_26 R Sum.inl) = X := fun X X' =>
    aux_eq_lem_16641 fun y => by
      simp only [aux_sym_206, aux_iff_lem_1132, aux_eq_lem_2384]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, X'.1.zero_mem⟩, rfl⟩⟩
  have hr : ∀ (X : M.toAuxStruct26.Sub ι) (X' : M.toAuxStruct26.Sub κ), (X.aux_sym_6126 X').map (matrixDef_26 R Sum.inr) = X' := fun X X' =>
    aux_eq_lem_16641 fun y => by
      simp only [aux_sym_206, aux_iff_lem_1132, aux_eq_lem_2384]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.aux_sym_6126 A') ((A ⊓ B).aux_sym_6126 A') = M.rel A B := by
    rw [← hl A A', eq_of_matrix_lem_12, hl]
    refine M.aux_eq_lem_146 (aux_eq_lem_16641 fun x => ?_)
    simp only [aux_iff_lem_49, aux_iff_lem_1132, iff_of_matrix_lem, aux_eq_lem_2384]
    tauto
  have h₂ : M.rel ((A ⊓ B).aux_sym_6126 A') ((A ⊓ B).aux_sym_6126 (A' ⊓ B')) = M.rel A' B' := by
    rw [← hr (A ⊓ B) A', eq_of_matrix_lem_12, hr]
    refine M.aux_eq_lem_146 (aux_eq_lem_16641 fun x => ?_)
    simp only [aux_iff_lem_49, aux_iff_lem_1132, iff_of_matrix_lem, aux_eq_lem_2384]
    tauto
  rw [← M.fld_2898, aux_eq_lem_6102, M.rel_add (aux_le_lem_2000 le_rfl inf_le_left) (aux_le_lem_2000 inf_le_left le_rfl), h₁, h₂]
end AuxStruct318

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem aux_le_lem_9167 (A : M.Sub ι) : 0 ≤ aux_sym_6360 A := ENNReal.toReal_nonneg
theorem aux_le_lem_1915 {A B : M.Sub ι} (h : A ≤ B) : aux_sym_6360 A ≤ aux_sym_6360 B := aux_sym_4351.monotone h
theorem aux_eq_lem_8229 {A B : M.Sub ι} (h : A ≤ B) (h' : aux_sym_6360 B ≤ aux_sym_6360 A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (aux_sym_4351 hlt).not_ge h'
theorem aux_eq_lem_7888 {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = aux_sym_6360 A - aux_sym_6360 B := by
  rw [aux_sym_6360, M.rel_add (bot_le : ⊥ ≤ B) h, ENNReal.toReal_add (aux_ne_lem_71 _ _) (aux_ne_lem_71 _ _), aux_sym_6360,
    add_sub_cancel_right]
theorem aux_eq_lem_3923 {A B : M.Sub ι} (h : B ≤ A) : AuxStruct315.aux_decl_247 A B = aux_sym_6360 A - aux_sym_6360 B := by
  rw [AuxStruct315.aux_decl_247, sup_eq_left.2 h, inf_eq_right.2 h, aux_eq_lem_4150, aux_eq_lem_4150]
theorem le_of_matrix_lem_153 (t : Matrix κ ι R) (A B : M.Sub ι) :
    AuxStruct315.aux_decl_247 (A.map t : M.Sub κ) (B.map t) + AuxStruct315.aux_decl_247 (A ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) (B ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) ≤
      AuxStruct315.aux_decl_247 A B := by
  simp only [AuxStruct315.aux_decl_247, aux_eq_lem_4150]
  have h₁ := eq_of_matrix_lem_354 t (A ⊔ B)
  have h₂ := eq_of_matrix_lem_354 t (A ⊓ B)
  have h₃ := aux_le_lem_1915 (M := M) (AuxStruct26.Sub.le_of_matrix_lem_2 t A B)
  have h₄ : aux_sym_6360 (A ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ ⊔ B ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) ≤ aux_sym_6360 ((A ⊔ B) ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) :=
    aux_le_lem_1915 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rw [AuxStruct26.Sub.of_matrix_lem_4] at h₁
  rw [← inf_inf_distrib_right]
  linarith
end aux_sym_3844

end aux_sym_4249
