module

public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Matrix.MatrixSubmoduleRingHom6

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
  simpa using M.rel_map (1 : Matrix ι ι R) A B

theorem aux_eq_lem_3497 (A B : M.toAuxStruct26.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by
  rw [sup_comm, aux_eq_lem_15046]

theorem aux_eq_lem_146 {A B B' : M.toAuxStruct26.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.fld_2898 A B, h, M.fld_2898]

theorem aux_le_lem_5168 {A A' : M.toAuxStruct26.Sub ι} (h : A ≤ A') (B : M.toAuxStruct26.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← aux_eq_lem_15046 M A, ← aux_eq_lem_15046 M A', M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem aux_le_lem_9646 (A : M.toAuxStruct26.Sub ι) {B B' : M.toAuxStruct26.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.fld_2898 A B, ← M.fld_2898 A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem eq_of_matrix_lem_12 (t : Matrix κ ι R) (A : M.toAuxStruct26.Sub ι) (B : M.toAuxStruct26.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.aux_sym_254 t) := by
  rw [← M.rel_map, aux_eq_lem_15046]

theorem eq_of_matrix_lem_384 (t : Matrix κ ι R) (A B : M.toAuxStruct26.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ aux_sym_254 t ⊥) := by
  rw [eq_of_matrix_lem_12, aux_eq_lem_126]

theorem eq_of_matrix_lem_687 (t : Matrix κ ι R) {A B : M.toAuxStruct26.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ aux_sym_254 t ⊥) := by
  rw [eq_of_matrix_lem_384]
  apply aux_eq_lem_146
  rw [sup_comm B (A ⊓ _), inf_sup_assoc_of_le _ h, inf_left_idem, sup_comm]

theorem eq_of_matrix_lem_835 (t : Matrix κ ι R) {A B : M.toAuxStruct26.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ aux_sym_254 t ⊥) B := by
  rw [eq_of_matrix_lem_687 M t h, M.rel_add le_sup_left (sup_le h inf_le_left), aux_eq_lem_3497]

theorem eq_of_matrix_lem_661 (t : Matrix κ ι R) {A B : M.toAuxStruct26.Sub ι}
    (h : (A ⊔ B) ⊓ aux_sym_254 t ⊥ = ⊥) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [eq_of_matrix_lem_384]
  apply aux_eq_lem_146
  conv_lhs => rw [← inf_of_le_left (le_sup_left : A ≤ A ⊔ B), inf_assoc, sup_comm B,
    ← inf_sup_assoc_of_le _ (le_sup_right : B ≤ A ⊔ B), h, bot_sup_eq]

theorem of_matrix_lem_44 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toAuxStruct26.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [eq_of_matrix_lem_384, eq_of_matrix_lem_11 h, sup_bot_eq]

private theorem aux_eq_lem_5009 (X : M.toAuxStruct26.Sub ι) (Y Z : M.toAuxStruct26.Sub κ) :
    M.rel (X.aux_sym_6126 Y) ((⊤ : M.toAuxStruct26.Sub ι).aux_sym_6126 Z) = M.rel Y Z := by
  rw [aux_eq_lem_12568 ⊤ Z, eq_of_matrix_lem_10, top_inf_eq, ← eq_of_matrix_lem_12]
  congr
  ext y
  simp only [aux_iff_lem_1537, aux_iff_lem_1132]
  exact ⟨fun ⟨x, ⟨_, hx⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩

private theorem aux_eq_lem_1860 (X W : M.toAuxStruct26.Sub ι) (Y : M.toAuxStruct26.Sub κ) :
    M.rel (X.aux_sym_6126 Y) (W.aux_sym_6126 (⊤ : M.toAuxStruct26.Sub κ)) = M.rel X W := by
  rw [aux_eq_lem_12568 W ⊤, eq_of_matrix_lem_10, inf_top_eq, ← eq_of_matrix_lem_12]
  congr
  ext y
  simp only [aux_iff_lem_1537, aux_iff_lem_1132]
  exact ⟨fun ⟨x, ⟨hx, _⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim y 0, ⟨hy, Y.1.zero_mem⟩, rfl⟩⟩

theorem aux_eq_lem_368 (A B : M.toAuxStruct26.Sub ι) (A' B' : M.toAuxStruct26.Sub κ) :
    M.rel (A.aux_sym_6126 A') (B.aux_sym_6126 B') = M.rel A B + M.rel A' B' := by
  rw [← M.fld_2898 (A.aux_sym_6126 A'), aux_eq_lem_6102,
    M.rel_add (aux_le_lem_2000 le_rfl inf_le_left) (aux_le_lem_2000 inf_le_left le_rfl),
    ← aux_eq_lem_1860 M A B A', ← aux_eq_lem_5009 M (A ⊓ B) A' B',
    ← M.fld_2898 _ (B.aux_sym_6126 ⊤), ← M.fld_2898 _ ((⊤ : M.toAuxStruct26.Sub ι).aux_sym_6126 B')]
  simp only [aux_eq_lem_6102, inf_top_eq]
end AuxStruct318

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_le_lem_9167 (A : M.Sub ι) : 0 ≤ aux_sym_6360 A := ENNReal.toReal_nonneg

theorem aux_le_lem_1915 {A B : M.Sub ι} (h : A ≤ B) : aux_sym_6360 A ≤ aux_sym_6360 B := aux_sym_4351.monotone h

theorem aux_eq_lem_8229 {A B : M.Sub ι} (h : A ≤ B) (h' : aux_sym_6360 B ≤ aux_sym_6360 A) : A = B :=
  h.eq_of_not_lt fun hl => (aux_sym_4351 hl).not_ge h'

theorem aux_eq_lem_7888 {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = aux_sym_6360 A - aux_sym_6360 B := by
  unfold aux_sym_6360
  rw [M.rel_add bot_le h, ENNReal.toReal_add (aux_ne_lem_71 A B) (aux_ne_lem_71 B ⊥),
    add_sub_cancel_right]

theorem aux_eq_lem_3923 {A B : M.Sub ι} (h : B ≤ A) : AuxStruct315.aux_decl_247 A B = aux_sym_6360 A - aux_sym_6360 B := by
  simp [AuxStruct315.aux_decl_247, h, aux_eq_lem_4150]

theorem le_of_matrix_lem_153 (t : Matrix κ ι R) (A B : M.Sub ι) :
    AuxStruct315.aux_decl_247 (A.map t : M.Sub κ) (B.map t) +
      AuxStruct315.aux_decl_247 (A ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) (B ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) ≤ AuxStruct315.aux_decl_247 A B := by
  simp only [AuxStruct315.aux_decl_247, aux_eq_lem_4150, ← AuxStruct26.Sub.of_matrix_lem_4, inf_inf_inf_comm, inf_idem]
  linarith [eq_of_matrix_lem_354 t (A ⊔ B), eq_of_matrix_lem_354 t (A ⊓ B), aux_le_lem_1915 (AuxStruct26.Sub.le_of_matrix_lem_2 t A B),
    aux_le_lem_1915 (M := M) (sup_le (inf_le_inf_right (AuxStruct26.Sub.aux_sym_254 t ⊥) (le_sup_left (b := B)))
      (inf_le_inf_right _ (le_sup_right (a := A))))]
end aux_sym_3844

end aux_sym_4249
