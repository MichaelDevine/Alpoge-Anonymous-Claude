module

public import Proofs.Measure.MeasureIntegrableIntegral25
public import Proofs.Measure.MeasureMatrixFilterLe2
import Proofs.General.AuxModule21

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} (d : AuxNs273 A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem matrix_lem_51 : aux_sym_9362 ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (aux_sym_9362 ℚ r) 1 := by
  ext k (i | i) <;> simp [one_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem matrix_eq_lem_143 : aux_sym_9362 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext k (i | i) <;> simp [one_apply]

theorem aux_sym_38 (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    aux_sym_4418 (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (aux_decl_255 (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S)) =
            Γ ⊓ S.aux_sym_254 (aux_sym_9362 ℚ r) ∧
      aux_decl_255 (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (aux_decl_255 (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S)) = ⊥ := by
  have aux_sym_4237 : ∀ {x}, x ∈ (aux_decl_255 (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S)).1 ↔
      ((fun i => x (.inl i)) ∈ Γ.1 ∧ (fun k => x (.inr k)) ∈ S.1) ∧
        aux_sym_47 A.M.W (aux_sym_9362 ℚ r) (fun i => x (.inl i)) = -fun k => x (.inr k) := by
    intro x
    simp only [aux_decl_255, matrix_lem_51, aux_iff_lem_49, aux_iff_lem_1132, iff_of_matrix_lem, aux_sym_334, aux_sym_573, aux_sym_324,
      eq_neg_iff_add_eq_zero]
  have fst : ∀ x, aux_sym_47 A.M.W (aux_sym_9362 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))) x = fun i => x (.inl i) :=
    fun x => by rw [matrix_eq_lem_143, aux_sym_573, aux_sym_324, aux_sym_2933, add_zero]
  refine ⟨aux_eq_lem_16641 fun y => ⟨?_, fun hy => ?_⟩, le_bot_iff.1 fun x hx => aux_sym_334.2 ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨h₁, h₂⟩, e⟩ := aux_sym_4237.1 hx
    rw [fst]
    exact ⟨h₁, iff_of_matrix_lem.2 (e ▸ S.1.neg_mem h₂)⟩
  · exact ⟨Sum.elim y (-aux_sym_47 A.M.W (aux_sym_9362 ℚ r) y), aux_sym_4237.2 ⟨⟨hy.1, S.1.neg_mem hy.2⟩, (neg_neg _).symm⟩, fst _⟩
  · have h₁ : (fun i => x (.inl i)) = 0 := fst x ▸ aux_sym_334.1 (iff_of_matrix_lem.1 hx.2)
    have h₂ := (aux_sym_4237.1 hx.1).2
    rw [h₁, LinearMap.map_zero, zero_eq_neg] at h₂
    funext k
    cases k
    exacts [congrFun h₁ _, congrFun h₂ _]

theorem matrix_eq_of_card_lem (h : aux_sym_3844.aux_sym_6360 Γ + aux_sym_3844.aux_sym_6360 S = aux_sym_3844.aux_sym_6360 (Γ ⊓ S.aux_sym_254 (aux_sym_9362 ℚ r)) + Fintype.card κ) :
    aux_sym_4418 (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S) = ⊤ := by
  have h₁ := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ (fromCols r (1 : Matrix κ κ ℤ))) (aux_decl_764 Γ S)
  have h₂ := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (aux_decl_255 (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S))
  have e₁ := congrArg aux_sym_3844.aux_sym_6360 (aux_sym_38 r Γ S).1
  have e₂ := congrArg aux_sym_3844.aux_sym_6360 (aux_sym_38 r Γ S).2
  rw [aux_sym_3844.aux_eq_zero_lem_1398] at e₂
  rw [aux_sym_3844.aux_eq_lem_431] at h₁
  refine aux_sym_3844.aux_eq_lem_8229 le_top ?_
  rw [aux_sym_3844.aux_eq_lem_930, A.mass]
  linarith

theorem matrix_log_le_of_finset_lem_2 (ν : AuxNs3 A) (hΓ : A.AuxNs457 Γ) (hS : A.AuxNs457 S)
    (top : aux_sym_4418 (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S) = ⊤) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.logSumDef_23 ν Γ + d.logSumDef_23 ν S + ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ (fromCols r (1 : Matrix κ κ ℤ)) (aux_decl_764 Γ S) +
        aux_sym_3844.aux_sym_6360 S * Real.log q - d.matrixLogDef_4 (aux_decl_764 Γ S) (fromCols (aux_sym_9362 ℚ r) (q • 1)) -
        aux_sym_9945 (Fintype.card ι + Fintype.card κ) ≤ d.logSumDef_23 ν (Γ ⊓ S.aux_sym_254 (aux_sym_9362 ℚ r)) := by
  have hsum := aux_lem_33532 hΓ hS
  have hK := of_matrix_lem_368 (fromCols r (1 : Matrix κ κ ℤ)) hsum
  have h₁ := d.log_sum_le_of_matrix_lem ν (fromCols r (1 : Matrix κ κ ℤ)) hsum s hs
  have h₂ := d.log_sum_le_of_matrix_lem ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have scale := d.matrix_log_lem_2 hΓ hS (aux_sym_9362 ℚ r) (1 : Matrix κ κ ℚ) hq.ne'
  have cut := d.matrix_card_le_lem_11 (aux_lem_2807 hsum (of_matrix_lem_107 (fromCols (aux_sym_9362 ℚ r) (q • (1 : Matrix κ κ ℚ))) aux_sym_9692))
  rw [top, d.aux_eq_zero_lem_1733, d.aux_eq_lem_9917 ν hΓ hS, ← d.eq_of_matrix_lem_790 hsum, matrix_lem_51] at h₁
  rw [(aux_sym_38 r Γ S).1, (aux_sym_38 r Γ S).2, d.aux_eq_zero_lem_23, Finset.sum_empty, ← d.eq_of_matrix_lem_790 hK, matrix_eq_lem_143] at h₂
  rw [AuxStruct26.Sub.aux_lem_78, abs_of_pos (Rat.cast_pos.2 hq), ← matrix_lem_51] at scale
  rw [← matrix_lem_51] at h₁
  linarith

end AuxNs2728
end aux_sym_4249
