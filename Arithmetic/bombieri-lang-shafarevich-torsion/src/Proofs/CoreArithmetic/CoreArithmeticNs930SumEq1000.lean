import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs930
open Matrix
open Fintype (card)
open MatrixLinearNs2372 (ConvexMeasureNs1494)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sum_eq_lem_1000 {c : ℝ} {Q : Matrix ι ι ℝ} {Q' : Matrix κ κ ℝ} {w : ι → ℝ} {w' : κ → ℝ}
    (h : ConvexMeasureNs1494 c Q w) (h' : ConvexMeasureNs1494 c Q' w') : ConvexMeasureNs1494 c (fromBlocks Q 0 0 Q') (Sum.elim w w') := by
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

theorem core_arithmetic_eq_of_matrix_lem_480 {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (h : M * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * M) :
    M.toBlocks₂₁ * A = D' * M.toBlocks₂₁ := by
  have := congrArg toBlocks₂₁ h
  rw [← fromBlocks_toBlocks M] at this
  simpa [fromBlocks_multiply] using this

theorem core_arithmetic_eq_of_matrix_lem_596 {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (C : Matrix κ ι R) (h : C * A = D' * C) :
    fromBlocks 0 0 C 0 * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * fromBlocks 0 0 C 0 := by
  simp [fromBlocks_multiply, h]

variable {Γ : Type} [Group Γ] {L : WittSubspaceNs1120 Γ ι} {L' : WittSubspaceNs1120 Γ κ} {Δ : Subgroup Γ}

theorem matrix_eq_lem_1758 {R : Type} [Ring R] (b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : IsAbsPropPred2 R b.toBlocks₂₁ = (IsAbsPropPred2 R b).toBlocks₂₁ := by
  ext; rfl

theorem matrix_eq_lem_2052 {R : Type} [Ring R] (a : Matrix κ ι ℤ) :
    IsAbsPropPred2 R (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = fromBlocks 0 0 (IsAbsPropPred2 R a) 0 := by
  simp [IsAbsPropPred2, fromBlocks_map]

theorem core_arithmetic_mem_of_matrix_lem_26 {b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (hb : b ∈ Hom (L.core_arithmetic_prop_lem_8 L') (L.core_arithmetic_prop_lem_8 L') Δ) :
    b.toBlocks₂₁ ∈ Hom L L' Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [matrix_eq_lem_1758]; exact core_arithmetic_eq_of_matrix_lem_480 (IsAbsPropPred2 ℝ b) hb.1
  · rw [matrix_eq_lem_1758]; exact core_arithmetic_eq_of_matrix_lem_480 (IsAbsPropPred2 CoreArithmeticNs2548 b) (hb.2 s hs)

theorem matrix_mem_lem_36 {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' Δ) :
    (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) ∈ Hom (L.core_arithmetic_prop_lem_8 L') (L.core_arithmetic_prop_lem_8 L') Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [matrix_eq_lem_2052]; exact core_arithmetic_eq_of_matrix_lem_596 (IsAbsPropPred2 ℝ a) ha.1
  · rw [matrix_eq_lem_2052]; exact core_arithmetic_eq_of_matrix_lem_596 (IsAbsPropPred2 CoreArithmeticNs2548 a) (ha.2 s hs)

def low : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ →+ Matrix κ ι ℤ where
  toFun M := M.toBlocks₂₁
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

theorem sum_mem_lem_1086 (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ) :
    (L.core_arithmetic_prop_lem_8 L').jᵀ * IsAbsPropPred2 ℝ (fromBlocks E 0 0 E') = fromBlocks (L.jᵀ * IsAbsPropPred2 ℝ E) 0 0 (L'.jᵀ * IsAbsPropPred2 ℝ E') := by
  simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, IsAbsPropPred2, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_map]

end TorsionPoints.P.CoreArithmeticNs930

open TorsionPoints Matrix in
theorem TorsionPoints.P.ExpStruct28 (h_step_hyp_31856 : TorsionPoints.AbelianHeightsNs446) (val_fld_2284 : TorsionPoints.IsMatrixLinearEqZeroPred12) (val_fld_3734 : TorsionPoints.MatrixStruct104) : TorsionPoints.IsCardExistsPred134 := by
  unfold IsCardExistsPred134 CoreArithmeticNs6
  intro Γ ι κ _ _ _ _ _ L L' R N c χ E E' w w' Δ hR hcard hc hc' hE h_exp_le_hyp_114 hw hw' hP
  have h_step_hyp_53932 := (h_step_hyp_31856 Γ ι κ L L').2.2.2.2 χ E E' hE h_exp_le_hyp_114
  have hA := (val_fld_2284 Γ (ι ⊕ κ) (L.core_arithmetic_prop_lem_8 L') χ _ Δ h_step_hyp_53932).1
  have hS := val_fld_3734 (ι ⊕ κ) R N c ((L.core_arithmetic_prop_lem_8 L').jᵀ * IsAbsPropPred2 ℝ (fromBlocks E 0 0 E')) (Sum.elim w w')
    (Hom (L.core_arithmetic_prop_lem_8 L') (L.core_arithmetic_prop_lem_8 L') Δ) hR (by rw [Fintype.card_sum]; exact hcard) hc hc'
    (by rw [TorsionPoints.P.CoreArithmeticNs930.sum_mem_lem_1086]; exact TorsionPoints.P.CoreArithmeticNs930.sum_eq_lem_1000 hw hw') hA hP
  intro a ha
  have h2 := AddSubgroup.mem_map_of_mem TorsionPoints.P.CoreArithmeticNs930.low (hS (TorsionPoints.P.CoreArithmeticNs930.matrix_mem_lem_36 ha))
  rw [AddMonoidHom.map_closure] at h2
  have h3 : TorsionPoints.P.CoreArithmeticNs930.low (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = a := toBlocks_fromBlocks₂₁ _ _ _ _
  rw [h3] at h2
  refine AddSubgroup.closure_mono ?_ h2
  rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
  exact ⟨TorsionPoints.P.CoreArithmeticNs930.core_arithmetic_mem_of_matrix_lem_26 hb, fun i j => hb' (Sum.inr i) (Sum.inl j)⟩
