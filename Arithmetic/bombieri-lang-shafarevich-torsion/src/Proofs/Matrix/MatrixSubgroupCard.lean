import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs1704
open Matrix
open Fintype (card)
open aux_sym_9078 (aux_sym_7418)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem aux_lem_13047 {c : ℝ} {Q : Matrix ι ι ℝ} {Q' : Matrix κ κ ℝ} {w : ι → ℝ} {w' : κ → ℝ}
    (h : aux_sym_7418 c Q w) (h' : aux_sym_7418 c Q' w') : aux_sym_7418 c (fromBlocks Q 0 0 Q') (Sum.elim w w') := by
  obtain ⟨s, p, e, q⟩ := h
  obtain ⟨s', p', e', q'⟩ := h'
  refine ⟨s.fromBlocks (by simp) s', ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact p i
    · exact p' i
  · rintro (i | i) (j | j)
    · simpa using e i j
    · simpa using (p i).le
    · simpa using (p' i).le
    · simpa using e' i j
  · intro m
    have hm := q (m ∘ Sum.inl)
    have hm' := q' (m ∘ Sum.inr)
    have key : m ⬝ᵥ fromBlocks Q 0 0 Q' *ᵥ m =
        (m ∘ Sum.inl) ⬝ᵥ Q *ᵥ (m ∘ Sum.inl) + (m ∘ Sum.inr) ⬝ᵥ Q' *ᵥ (m ∘ Sum.inr) := by
      simp only [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mulVec,
        add_zero, zero_add, Function.comp_apply]
    rw [key, Fintype.sum_sum_type, mul_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact add_le_add hm hm'

theorem eq_of_matrix_lem_479 {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (h : M * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * M) :
    M.toBlocks₂₁ * A = D' * M.toBlocks₂₁ := by
  have := congrArg toBlocks₂₁ h
  rw [← fromBlocks_toBlocks M] at this
  simpa [fromBlocks_multiply] using this

theorem eq_of_matrix_lem_623 {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (C : Matrix κ ι R) (h : C * A = D' * C) :
    fromBlocks 0 0 C 0 * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * fromBlocks 0 0 C 0 := by
  simp [fromBlocks_multiply, h]

variable {Γ : Type} [Group Γ] {L : aux_sym_10109 Γ ι} {L' : aux_sym_10109 Γ κ} {Δ : Subgroup Γ}

theorem eq_of_matrix_lem_532 {R : Type} [Ring R] (b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : aux_sym_364 R b.toBlocks₂₁ = (aux_sym_364 R b).toBlocks₂₁ := by
  ext; rfl

theorem matrix_eq_lem_237 {R : Type} [Ring R] (a : Matrix κ ι ℤ) :
    aux_sym_364 R (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = fromBlocks 0 0 (aux_sym_364 R a) 0 := by
  simp [aux_sym_364, fromBlocks_map]

theorem mem_of_matrix_lem_22 {b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (hb : b ∈ Hom (L.aux_sym_39 L') (L.aux_sym_39 L') Δ) :
    b.toBlocks₂₁ ∈ Hom L L' Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [eq_of_matrix_lem_532]; exact eq_of_matrix_lem_479 (aux_sym_364 ℝ b) hb.1
  · rw [eq_of_matrix_lem_532]; exact eq_of_matrix_lem_479 (aux_sym_364 aux_sym_6885 b) (hb.2 s hs)

theorem matrix_mem_lem_3 {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' Δ) :
    (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) ∈ Hom (L.aux_sym_39 L') (L.aux_sym_39 L') Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [matrix_eq_lem_237]; exact eq_of_matrix_lem_623 (aux_sym_364 ℝ a) ha.1
  · rw [matrix_eq_lem_237]; exact eq_of_matrix_lem_623 (aux_sym_364 aux_sym_6885 a) (ha.2 s hs)

def low : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ →+ Matrix κ ι ℤ where
  toFun M := M.toBlocks₂₁
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

theorem aux_lem_17585 (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ) :
    (L.aux_sym_39 L').jᵀ * aux_sym_364 ℝ (fromBlocks E 0 0 E') = fromBlocks (L.jᵀ * aux_sym_364 ℝ E) 0 0 (L'.jᵀ * aux_sym_364 ℝ E') := by
  simp [aux_sym_10109.aux_sym_39, aux_sym_364, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_map]

end aux_sym_9716.P.AuxNs1704

open aux_sym_9716 Matrix in
theorem aux_sym_9716.P.aux_sym_8430 (h_step_28099 : aux_sym_9716.aux_sym_8266) (aux_sym_3837 : aux_sym_9716.auxDef_3765) (aux_sym_6236 : aux_sym_9716.matrixCardDef_7) : aux_sym_9716.auxDef_13383 := by
  unfold auxDef_13383 AuxNs21
  intro Γ ι κ _ _ _ _ _ L L' R N c χ E E' w w' Δ hR hcard hc hc' hE h_step_42058 hw hw' hP
  have h_step_47734 := (h_step_28099 Γ ι κ L L').2.2.2.2 χ E E' hE h_step_42058
  have hA := (aux_sym_3837 Γ (ι ⊕ κ) (L.aux_sym_39 L') χ _ Δ h_step_47734).1
  have hS := aux_sym_6236 (ι ⊕ κ) R N c ((L.aux_sym_39 L').jᵀ * aux_sym_364 ℝ (fromBlocks E 0 0 E')) (Sum.elim w w')
    (Hom (L.aux_sym_39 L') (L.aux_sym_39 L') Δ) hR (by rw [Fintype.card_sum]; exact hcard) hc hc'
    (by rw [aux_sym_9716.P.AuxNs1704.aux_lem_17585]; exact aux_sym_9716.P.AuxNs1704.aux_lem_13047 hw hw') hA hP
  intro a ha
  have h2 := AddSubgroup.mem_map_of_mem aux_sym_9716.P.AuxNs1704.low (hS (aux_sym_9716.P.AuxNs1704.matrix_mem_lem_3 ha))
  rw [AddMonoidHom.map_closure] at h2
  have h3 : aux_sym_9716.P.AuxNs1704.low (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = a := toBlocks_fromBlocks₂₁ _ _ _ _
  rw [h3] at h2
  refine AddSubgroup.closure_mono ?_ h2
  rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
  exact ⟨aux_sym_9716.P.AuxNs1704.mem_of_matrix_lem_22 hb, fun i j => hb' (Sum.inr i) (Sum.inl j)⟩
