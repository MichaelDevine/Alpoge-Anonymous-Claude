module
public import Proofs.Galois.GaloisNumberFieldAlgHomEq24

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem eq_zero_of_list_lem (l : List h.W.M.F) (hl : ∀ x ∈ l, x.aux_sym_181 = 0) :
    (l.foldr (· ⊞₂ ·) 0).aux_sym_181 = 0 := by
  induction l with
  | nil => exact aux_sym_6440.aux_sym_8397
  | cons a l ih =>
    rw [List.foldr_cons, aux_sym_6440.aux_eq_lem_2289, hl a List.mem_cons_self,
      ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), add_zero]

theorem aux_eq_lem_2335 (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) (c : ℝ) :
    g • y.aux_sym_366 c = (g • y).aux_sym_366 c := by
  rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_2644, ← AuxStruct53.aux_eq_lem_22]

theorem aux_eq_zero_lem_1990 (p : h.W.M.F) (hp : aux_sym_6945 p) (hm : p.aux_sym_181 = 0) :
    ∃ p' : h.W.M.F, aux_sym_6945 p' ∧ p ⊞₂ p' = 0 ∧ ∀ y : h.W.M.F, aux_sym_6129 y p + aux_sym_6129 y p' = 0 := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, aux_sym_6945 (h.alg_hom_aux_3 σ p) := fun σ g => by rw [← h.eq_of_alg_hom_lem_275, hp g]
  set s : Finset (L ≃ₐ[ℚ] L) := Finset.univ.erase 1 with hs
  set p' : h.W.M.F := aux_sym_4518 s (fun σ => h.alg_hom_aux_3 σ p) with hp'
  have hinv : aux_sym_6945 p' := (aux_lem_2902 (X := h.W.M.F)).1.aux_sym_4518 (fun σ _ => hσ σ)
  have hsum : ∀ y : h.W.M.F, ∑ σ, aux_sym_6129 y (h.alg_hom_aux_3 σ p) = 0 := by
    intro y
    have e := h.alg_hom_card_eq_lem_3 p hp y
    rw [finsum_eq_sum_of_fintype, hm, mul_zero] at e
    exact e
  have h1 : ∀ y : h.W.M.F, 0 ≤ aux_sym_6129 y p + aux_sym_6129 y p' := by
    intro y
    have e := hsum y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[ℚ] L)), (h.eq_of_alg_hom_lem_245 1 1 p).2] at e
    have e2 := sum_lem_175 y s (fun σ => h.alg_hom_aux_3 σ p)
    linarith
  set q : h.W.M.F := p ⊞₂ p' with hq
  have h_step_42988 : ∀ y : h.W.M.F, 0 ≤ aux_sym_6129 y q := fun y => (h1 y).trans (aux_lem_27896 y p p')
  have h_step_44071 : aux_sym_6945 q := (aux_lem_2902 (X := h.W.M.F)).1.box p hp p' hinv
  have aux_sym_1714 : q.aux_sym_181 = 0 := by
    rw [hq, aux_sym_6440.aux_eq_lem_2289, hm, zero_add, hp']
    apply h.eq_zero_of_list_lem
    intro x hx
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hx
    rw [(h.eq_zero_of_alg_hom_lem_27 σ p).1, hm]
  have hsq : ∑ σ, aux_sym_6129 q (h.alg_hom_aux_3 σ q) = 0 := by
    have e := h.alg_hom_card_eq_lem_3 q h_step_44071 q
    simp only [finsum_eq_sum_of_fintype, aux_sym_1714, mul_zero] at e
    exact e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ aux_sym_6129 q (h.alg_hom_aux_3 σ q) := fun σ _ => by
    rw [aux_sym_876]; exact h_step_42988 _
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsq 1 (Finset.mem_univ _)
  rw [(h.eq_of_alg_hom_lem_245 1 1 q).2, aux_sym_2604] at h0
  have aux_sym_2439 : q = 0 := aux_iff_lem_479.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  exact ⟨p', hinv, aux_sym_2439, fun y => le_antisymm (aux_le_lem_7342 aux_sym_2439 y) (h1 y)⟩

theorem aux_eq_zero_lem_21 (p : h.W.M.F) (hp : aux_sym_6945 p) :
    ∃ p' : h.W.M.F, aux_sym_6945 p' ∧ aux_sym_6440.aux_sym_9799 p p' ∧ ∀ y : h.W.M.F, aux_sym_6129 y p + aux_sym_6129 y p' = 0 := by
  have h_step_42243 : aux_sym_4249.aux_sym_127 (h.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact h.W.mass
  set m : ℝ := p.aux_sym_181 with h_step_20199
  set c : h.W.M.F := p.aux_sym_2728 with h_step_47321
  have hp_eq : p = c.aux_sym_366 m := by
    rw [h_step_47321, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_752, neg_add_cancel, aux_sym_6440.aux_eq_lem_6083]
  have hc : aux_sym_6945 c := fun g => by
    rw [h_step_47321, aux_sym_6440.aux_sym_2728, h.aux_eq_lem_2335, hp g]
  obtain ⟨q', h_step_17692, h_step_19063, hip⟩ := h.aux_eq_zero_lem_1990 c hc (by rw [h_step_47321, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_11344, h_step_42243]; ring)
  refine ⟨q'.aux_sym_366 (-m), fun g => by rw [h.aux_eq_lem_2335, h_step_17692 g], ?_, fun y => ?_⟩
  · show p ⊞₂ q'.aux_sym_366 (-m) = 0
    rw [hp_eq, aux_sym_6440.aux_eq_lem_14433, aux_sym_7494 c, aux_sym_6440.aux_eq_lem_14433, aux_sym_6440.aux_eq_lem_752, aux_sym_7494 q', h_step_19063,
      neg_add_cancel, aux_sym_6440.aux_eq_lem_6083]
  · have e1 := aux_sym_6440.aux_eq_lem_12527 y c m
    rw [← hp_eq] at e1
    have e2 := aux_sym_6440.aux_eq_lem_12527 y q' (-m)
    linarith [hip y]

theorem dist_eq_lem_15 (p : h.W.M.F) (hp : aux_sym_6945 p) (x y : h.W.M.F) :
    aux_sym_6129 (x ⊞₂ y) p = aux_sym_6129 x p + aux_sym_6129 y p ∧ (x ⊞₂ p) ⊞₂ y = (x ⊞₂ y) ⊞₂ p ∧ dist (x ⊞₂ p) (y ⊞₂ p) = dist x y := by
  obtain ⟨p', -, h_step_19063, hip⟩ := h.aux_eq_zero_lem_21 p hp
  have h_step_768 : p ⊞₂ p' = 0 := h_step_19063
  have hx : aux_sym_5591 p p' x := hip x
  have hy : aux_sym_5591 p p' y := hip y
  refine ⟨?_, ?_, aux_sym_5591.dist_lem_19 h_step_768 hx hy⟩
  · rw [aux_sym_876, aux_sym_5591.aux_eq_lem_12972 h_step_768 hx hy, aux_sym_876 p x, aux_sym_876 p y]
  · rw [aux_sym_7494 (x ⊞₂ p) y, ← aux_sym_5591.aux_lem_58 h_step_768 hy hx, aux_sym_7494 y x]

end Ext

end aux_sym_9833.Field
