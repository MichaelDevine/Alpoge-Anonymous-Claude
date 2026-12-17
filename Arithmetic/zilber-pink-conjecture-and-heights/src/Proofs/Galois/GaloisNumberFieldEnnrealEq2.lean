module
public import Proofs.Galois.GaloisNumberFieldMatrixEq20
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Measure.MeasureMatrixDetLe7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace aux_sym_9833.Field
open aux_sym_4249

namespace GaloisNumberFieldNs72

section h_step_22916
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

theorem aux_eq_lem_5336 {κ ι : Type} (f : κ → ι) : aux_decl_305 b (aux_sym_10991 L f) = aux_sym_10991 ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [aux_decl_305, aux_sym_10991, hi, hc, Finsupp.single_apply]

theorem aux_eq_lem_1441 (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : aux_sym_2775 R e = aux_sym_10991 R e.symm := by
  ext k i
  unfold aux_sym_2775 aux_sym_10991
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end h_step_22916

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem card_lem_2 : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem aux_lem_7366 (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.aux_sym_6126 S') =
      aux_sym_279.aux_decl_290 (Equiv.sumProdDistrib κ κ' h.D).symm (aux_sym_279.aux_decl_764 (h.e κ S) (h.e κ' S')) := by
  have aux_sym_1270 : aux_sym_10991 ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) * aux_sym_10991 ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm = 1 := by
    rw [aux_eq_lem_16193, show (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D)) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).symm_apply_apply, aux_eq_lem_6557]
  have hst : aux_sym_10991 ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm * aux_sym_10991 ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) = 1 := by
    rw [aux_eq_lem_16193, show (⇑(Equiv.sumProdDistrib κ κ' h.D) ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).apply_symm_apply, aux_eq_lem_6557]
  have h1 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inl : κ × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inl id := by
    funext x; rfl
  have h2 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inr : κ' × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inr id := by
    funext x; rfl
  show _ = AuxStruct26.Sub.map (aux_sym_2775 ℚ (Equiv.sumProdDistrib κ κ' h.D).symm) (AuxStruct26.Sub.aux_sym_6126 (h.e κ S) (h.e κ' S'))
  rw [AuxStruct26.Sub.aux_eq_lem_12568 S S', map_inf, h.matrix_fld_15, h.matrix_fld_15, aux_eq_lem_5336, aux_eq_lem_5336, AuxStruct26.Sub.aux_eq_lem_12568 (h.e κ S),
    aux_eq_lem_1441, Equiv.symm_symm, AuxStruct26.Sub.eq_of_matrix_lem_882 aux_sym_1270 hst, AuxStruct26.Sub.eq_of_matrix_lem_9, AuxStruct26.Sub.aux_eq_lem_255,
    AuxStruct26.Sub.aux_eq_lem_255, aux_eq_lem_16193, aux_eq_lem_16193, h1, h2]

end GaloisNumberFieldNs72

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem aux_le_lem_6387 (S : h.W.M.Sub κ) (hS : h.W.AuxNs457 S) : h.auxDef_6549 S ≤ 0 := by
  unfold auxDef_6549
  exact div_nonpos_of_nonpos_of_nonneg (h.deg.nonpos _ (h.aux_sym_10175 S hS)) (Nat.cast_nonneg _)

theorem aux_eq_lem_4939 (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') (hS : h.W.AuxNs457 S) (hS' : h.W.AuxNs457 S') :
    h.auxDef_6549 (S.aux_sym_6126 S') = h.auxDef_6549 S + h.auxDef_6549 S' := by
  unfold auxDef_6549
  have hW := h.aux_sym_10175 S hS
  have hW' := h.aux_sym_10175 S' hS'
  rw [GaloisNumberFieldNs72.aux_lem_7366, h.deg.reindex _ _ (AuxStruct26.AuxNs457.aux_sym_6126 hW hW'), h.deg.aux_sym_6126 _ _ hW hW', add_div]

theorem aux_eq_lem_12706 (σ : κ ≃ κ') (S : h.W.M.Sub κ) (hS : h.W.AuxNs457 S) :
    h.auxDef_6549 (S.map (aux_sym_2775 L σ)) = h.auxDef_6549 S := by
  unfold auxDef_6549
  have hm : aux_decl_305 h.b (aux_sym_2775 L σ) = aux_sym_2775 ℚ (σ.prodCongr (Equiv.refl h.D)) := by
    rw [GaloisNumberFieldNs72.aux_eq_lem_1441, GaloisNumberFieldNs72.aux_eq_lem_1441, GaloisNumberFieldNs72.aux_eq_lem_5336]
    rfl
  rw [h.e_map, hm]
  congr 1
  exact h.deg.reindex _ _ (h.aux_sym_10175 S hS)

theorem aux_eq_lem_13309 (g : aux_sym_4202 aux_sym_247) (S : h.W.M.Sub κ) (hS : h.W.AuxNs457 S) :
    h.auxDef_6549 ((h.W.act.hom g).app κ S) = h.auxDef_6549 S := by
  unfold auxDef_6549
  rw [h.aux_sym_10225, h.deg.act g _ (h.aux_sym_10175 S hS)]

end Ext

end aux_sym_9833.Field
