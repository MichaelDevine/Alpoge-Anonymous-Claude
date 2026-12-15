import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284

namespace Arithmetic2.AbelianHeightsStateNs

namespace MatrixLinearNs1160

variable {μ ν F : Type} [Field F]

theorem inj_prop_of_matrix_det_lem_4 {r : ℕ} (M : Matrix μ ν F) (a : Fin r → μ) (b : Fin r → ν)
    (h : (M.submatrix a b).det ≠ 0) : Function.Injective a := by
  intro i j hij
  by_contra coeff_ne_zero_of_val_lem
  exact h (Matrix.det_zero_of_row_eq coeff_ne_zero_of_val_lem (by ext k; simp [hij]))

theorem inj_prop_of_matrix_det_lem {r : ℕ} (M : Matrix μ ν F) (a : Fin r → μ) (b : Fin r → ν)
    (h : (M.submatrix a b).det ≠ 0) : Function.Injective b := by
  intro i j hij
  by_contra coeff_ne_zero_of_val_lem
  exact h (Matrix.det_zero_of_column_eq coeff_ne_zero_of_val_lem (by intro k; simp [hij]))

theorem det_sum_eq_of_matrix_lem_42 {r : ℕ} (M : Matrix μ ν F) (i : μ) (a : Fin r → μ) (c : Fin (r + 1) → ν) :
    (M.submatrix (Fin.cons i a) c).det =
      ∑ k, M i (c k) * ((-1) ^ (k : ℕ) * (M.submatrix a (c ∘ k.succAbove)).det) := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrows : (Fin.cons i a : Fin (r + 1) → μ) ∘ Fin.succ = a := funext fun k => Fin.cons_succ _ _ _
  simp only [Matrix.submatrix_apply, Fin.cons_zero, Matrix.submatrix_submatrix, hrows]
  ring

end MatrixLinearNs1160

open MatrixLinearNs1160 in
theorem polynomial_rings_eq_lem_7080 : MatrixLinearNs1160 := by
  classical
  intro μ ν F _ _ _ M hcard
  let Q : ℕ → Prop := fun n => ∃ (a : Fin n → μ) (b : Fin n → ν), (M.submatrix a b).det ≠ 0
  have h_ne_zero_hyp_604 : Q 0 := ⟨Fin.elim0, Fin.elim0, by simp [Matrix.det_isEmpty]⟩
  set r := Nat.findGreatest Q (Fintype.card μ) with hr
  have h_card_le_hyp_374 : r ≤ Fintype.card μ := Nat.findGreatest_le _
  obtain ⟨a, b, hab⟩ : Q r := Nat.findGreatest_spec (Nat.zero_le _) h_ne_zero_hyp_604
  have hmax : ∀ (a' : Fin (r + 1) → μ) (b' : Fin (r + 1) → ν), (M.submatrix a' b').det = 0 := by
    intro a' b'
    by_contra coeff_ne_zero_of_val_lem
    have hle : r + 1 ≤ Fintype.card μ := by
      simpa using Fintype.card_le_of_injective a' (inj_prop_of_matrix_det_lem_4 M a' b' coeff_ne_zero_of_val_lem)
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) hle ⟨a', b', coeff_ne_zero_of_val_lem⟩
  have hb := inj_prop_of_matrix_det_lem M a b hab
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : ∃ ideal_zmod_eventually_lem, ideal_zmod_eventually_lem ∉ Set.range b := by
    by_contra h
    push Not at h
    have : Fintype.card ν ≤ r := by simpa using Fintype.card_le_of_surjective b fun j => h j
    omega
  set c : Fin (r + 1) → ν := Fin.cons ideal_zmod_eventually_lem b with h_step_hyp_53444
  have hc : Function.Injective c := Fin.cons_injective_iff.2 ⟨hj0, hb⟩
  set w : Fin (r + 1) → F := fun k => (-1) ^ (k : ℕ) * (M.submatrix a (c ∘ k.succAbove)).det with h_step_hyp_24272
  set u : ν → F := fun j => ∑ k, if c k = j then w k else 0 with h_step_hyp_42056
  have hu : ∀ k, u (c k) = w k := by intro k; simp [h_step_hyp_42056, hc.eq_iff]
  refine ⟨r, u, h_card_le_hyp_374, ?_, ?_, ?_⟩
  · intro h0
    have hcols : c ∘ Fin.succ = b := funext fun k => by simp [h_step_hyp_53444]
    have h1 := hu 0
    rw [h0] at h1
    apply hab
    simpa [h_step_hyp_24272, hcols] using h1.symm
  · ext i
    have matrix_linear_eq_lem_5150 := det_sum_eq_of_matrix_lem_42 M i a c
    rw [hmax] at matrix_linear_eq_lem_5150
    simp only [Matrix.mulVec, dotProduct, h_step_hyp_42056, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ matrix_linear_eq_lem_5150.symm
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_ite, h_step_hyp_24272]
  · intro j
    by_cases hj : ∃ k, c k = j
    · obtain ⟨k, rfl⟩ := hj
      right
      refine ⟨a, c ∘ k.succAbove, ?_⟩
      rw [hu k]
      rcases neg_one_pow_eq_or F (k : ℕ) with h | h <;> simp [h_step_hyp_24272, h]
    · left
      push Not at hj
      simp [h_step_hyp_42056, hj]

end Arithmetic2.AbelianHeightsStateNs
