module
public import Proofs.Galois.GaloisNumberFieldMatrix39
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Matrix.MatrixTendstoNhdsEq8
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Matrix.MatrixSubmoduleLog5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace GaloisNumberFieldNs49


theorem aux_eq_lem_7914 {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    aux_sym_2775 ℚ f * aux_sym_2775 ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, aux_sym_2775, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section aux_sym_8954
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem aux_lem_15871 : aux_decl_305 b (aux_sym_10991 L (Sum.inl : κ → κ ⊕ κ')) =
    aux_sym_10991 ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * aux_sym_2775 ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply]
    · simp [aux_decl_305, aux_sym_10991, aux_sym_2775]
  · intro x _ hx
    simp [aux_sym_10991, hx]
  · simp

theorem aux_lem_4128 : aux_decl_305 b (aux_sym_10991 L (Sum.inr : κ' → κ ⊕ κ')) =
    aux_sym_10991 ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * aux_sym_2775 ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [aux_decl_305, aux_sym_10991, aux_sym_2775]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [aux_decl_305, aux_sym_10991, aux_sym_2775, Finsupp.single_apply]
  · intro x _ hx
    simp [aux_sym_10991, hx]
  · simp

end aux_sym_8954

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_7366 (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.aux_sym_6126 S') =
      aux_sym_279.aux_decl_290 (Equiv.sumProdDistrib κ κ' h.D).symm (aux_sym_279.aux_decl_764 (h.e κ S) (h.e κ' S')) := by
  dsimp only [aux_sym_279.aux_decl_290, aux_sym_279.aux_decl_764]
  rw [AuxStruct26.Sub.eq_of_matrix_lem_882 (s := aux_sym_2775 ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using aux_eq_lem_7914 (Equiv.sumProdDistrib κ κ' h.D).symm)
      (aux_eq_lem_7914 (Equiv.sumProdDistrib κ κ' h.D)),
    AuxStruct26.Sub.aux_eq_lem_12568, AuxStruct26.Sub.aux_eq_lem_12568, map_inf, h.matrix_fld_15, h.matrix_fld_15, AuxStruct26.Sub.eq_of_matrix_lem_9, AuxStruct26.Sub.aux_eq_lem_255,
    AuxStruct26.Sub.aux_eq_lem_255, aux_lem_15871, aux_lem_4128]


theorem of_matrix_lem_86 {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ (𝓞 L)) {ι κ : Type} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι (𝓞 L)) :
    aux_decl_305 ω (AuxNs6798.aux_decl_172 t) =
      (AuxNs6798.aux_decl_172 (aux_decl_305 ω t)).submatrix id (Equiv.sumProdDistrib ι κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · simp [aux_decl_305, AuxNs6798.aux_decl_172]
  · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
      first
        | simp [aux_decl_305, AuxNs6798.aux_decl_172, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
        | simp [aux_decl_305, AuxNs6798.aux_decl_172, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
        | simp [aux_decl_305, AuxNs6798.aux_decl_172, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
        | simp [aux_decl_305, AuxNs6798.aux_decl_172, Matrix.one_apply, Finsupp.single_apply]

theorem aux_lem_7822 (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') ((⊤ : h.W.M.Sub κ).aux_sym_6126 S') =
      aux_sym_279.aux_decl_290 (Equiv.sumProdDistrib κ κ' h.D).symm (aux_sym_279.aux_decl_764 ⊤ (h.e κ' S')) := by
  rw [aux_lem_7366, map_top]

end GaloisNumberFieldNs49

end aux_sym_9833.Field
