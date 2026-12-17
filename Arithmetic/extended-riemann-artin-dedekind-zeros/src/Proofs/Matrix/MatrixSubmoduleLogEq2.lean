module

public import Proofs.Measure.MeasureIntegrableIntegralLe53
public import Proofs.Measure.MeasureMatrixFilterLe7
import Proofs.General.AuxModule21

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} (d : AuxNs273 A) {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem matrix_lem_51 : aux_sym_9362 ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (aux_sym_9362 ℚ r) 1 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem matrix_eq_lem_143 : aux_sym_9362 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
theorem aux_sym_38 (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    aux_sym_4418 (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
          (aux_decl_255 (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S)) =
            Γ ⊓ S.aux_sym_254 (aux_sym_9362 ℚ r) ∧
      aux_decl_255 (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
        (aux_decl_255 (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S)) = ⊥ := by
  simp only [aux_sym_4418, aux_decl_255, aux_decl_764, matrix_eq_lem_143, matrix_lem_51]
  refine ⟨AuxStruct26.Sub.ext fun y => ?_, bot_unique fun x hx => ?_⟩
  · simp only [AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.iff_of_matrix_lem,
      AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot, aux_sym_573, aux_sym_324, aux_sym_2933,
      add_zero]
    constructor
    · rintro ⟨x, ⟨⟨h₁, h₂⟩, h₃⟩, rfl⟩
      exact ⟨h₁, eq_neg_of_add_eq_zero_left h₃ ▸ neg_mem h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨Sum.elim y (-aux_sym_47 _ (aux_sym_9362 ℚ r) y), ⟨⟨h₁, neg_mem h₂⟩, add_neg_cancel _⟩, rfl⟩
  · simp only [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65,
      Submodule.mem_bot, aux_sym_573, aux_sym_324, aux_sym_2933, add_zero] at hx ⊢
    obtain ⟨⟨-, h₁⟩, h₂⟩ := hx
    rw [h₂, map_zero, zero_add] at h₁
    ext (i | k)
    exacts [congrFun h₂ i, congrFun h₁ k]
theorem matrix_eq_of_card_lem
    (h : aux_sym_3844.aux_sym_6360 Γ + aux_sym_3844.aux_sym_6360 S = aux_sym_3844.aux_sym_6360 (Γ ⊓ S.aux_sym_254 (aux_sym_9362 ℚ r)) + Fintype.card κ) :
    aux_sym_4418 (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S) = ⊤ := by
  obtain ⟨h₁, h₂⟩ := aux_sym_38 r Γ S
  have e₁ : aux_sym_3844.aux_sym_6360 (aux_decl_764 Γ S) = aux_sym_3844.aux_sym_6360 (aux_sym_4418 (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S)) +
      aux_sym_3844.aux_sym_6360 (aux_decl_255 (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S)) := aux_sym_3844.eq_of_matrix_lem_354 _ _
  have e₂ := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (aux_decl_255 (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S))
  rw [show AuxStruct26.Sub.map _ _ = _ from h₁, show _ ⊓ _ = _ from h₂, aux_sym_3844.aux_eq_zero_lem_1398, add_zero] at e₂
  refine aux_sym_3844.aux_eq_lem_8229 le_top ?_
  rw [aux_sym_3844.aux_eq_lem_930, A.mass, mul_one]
  linarith [aux_sym_3844.aux_eq_lem_431 Γ S]
theorem matrix_log_le_of_finset_lem_2 (ν : AuxNs3 A) (hΓ : A.AuxNs457 Γ) (hS : A.AuxNs457 S)
    (top : aux_sym_4418 (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S) = ⊤) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.logSumDef_23 ν Γ + d.logSumDef_23 ν S + ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ (fromCols r (1 : Matrix κ κ ℤ))
          (aux_decl_764 Γ S) +
        aux_sym_3844.aux_sym_6360 S * Real.log q - d.matrixLogDef_4 (aux_decl_764 Γ S) (fromCols (aux_sym_9362 ℚ r) (q • 1)) -
        aux_sym_9945 (Fintype.card ι + Fintype.card κ) ≤ d.logSumDef_23 ν (Γ ⊓ S.aux_sym_254 (aux_sym_9362 ℚ r)) := by
  have hX := aux_lem_33532 hΓ hS
  have hK := of_matrix_lem_368 (fromCols r (1 : Matrix κ κ ℤ)) hX
  obtain ⟨h₁, h₂⟩ := aux_sym_38 r Γ S
  have a := d.log_sum_le_of_matrix_lem ν (fromCols r (1 : Matrix κ κ ℤ)) hX s hs
  have b := d.log_sum_le_of_matrix_lem ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅
    (Finset.disjoint_empty_left _)
  rw [← d.eq_of_matrix_lem_790 hX, matrix_lem_51, top, d.aux_eq_zero_lem_1733, d.aux_eq_lem_9917 ν hΓ hS] at a
  rw [← d.eq_of_matrix_lem_790 hK, matrix_eq_lem_143, h₁, h₂, d.aux_eq_zero_lem_23, Finset.sum_empty] at b
  have c := d.matrix_log_lem_2 hΓ hS (aux_sym_9362 ℚ r) 1 hq.ne'
  have e := d.matrix_card_le_lem_11 (aux_lem_2807 hX (of_matrix_lem_107 (fromCols (aux_sym_9362 ℚ r) (q • 1)) aux_sym_9692))
  rw [AuxStruct26.Sub.aux_lem_78, abs_of_pos (Rat.cast_pos.2 hq)] at c
  simp only [aux_decl_255, matrix_lem_51] at a b
  linarith
end AuxNs2728
end aux_sym_4249
