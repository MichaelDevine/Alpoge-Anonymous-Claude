module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380
open Polynomial

variable {F : Type} [Field F]

private noncomputable def polyDef_153 (b a : F) (P : F[X]) : F[X] :=
  C b * P.comp (X + C 1) - C a * P

private theorem of_poly_lem_283 {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (a : F)
    (k : ℕ) :
    expPolySum_2 α (fun i => polyDef_153 (α i) a (P i)) k =
      expPolySum_2 α P (k + 1) - a * expPolySum_2 α P k := by
  unfold expPolySum_2 polyDef_153
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X, Nat.cast_add,
    Nat.cast_one, pow_succ]
  ring

private theorem poly_le_lem_181 (b a : F) (P : F[X]) :
    (polyDef_153 b a P).natDegree ≤ P.natDegree := by
  unfold polyDef_153
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ?_)
    (natDegree_C_mul_le _ _))
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

private theorem poly_coeff_eq_lem_35 (P : F[X]) :
    (P.comp (X + C 1)).coeff P.natDegree = P.leadingCoeff := by
  have h : (P.comp (X + C 1)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  rw [← h, coeff_natDegree, leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
    leadingCoeff_X_add_C, one_pow, mul_one]

private theorem eq_zero_of_poly_lem_32 {b a : F} (hba : b ≠ a) {P : F[X]}
    (h : polyDef_153 b a P = 0) : P = 0 := by
  have hc := congrArg (fun Q => Q.coeff P.natDegree) h
  simp only [polyDef_153, coeff_sub, coeff_C_mul, poly_coeff_eq_lem_35,
    coeff_natDegree, coeff_zero] at hc
  have : (b - a) * P.leadingCoeff = 0 := by rw [sub_mul]; exact hc
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) hba
  · exact leadingCoeff_eq_zero.mp h1

private theorem eq_zero_of_poly_lem_39 (a : F) {P : F[X]}
    (hP : P.natDegree = 0) : polyDef_153 a a P = 0 := by
  rw [eq_C_of_natDegree_eq_zero hP]
  simp [polyDef_153]

private theorem poly_lt_lem_15 (a : F) {P : F[X]} (hP : 0 < P.natDegree) :
    (polyDef_153 a a P).natDegree < P.natDegree := by
  have aux_sym_8921 : (P.comp (X + C 1)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hR : P.comp (X + C 1) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at aux_sym_8921
    omega
  have hlt : (P.comp (X + C 1) - P).natDegree < P.natDegree := by
    by_cases h0 : P.comp (X + C 1) - P = 0
    · rw [h0, natDegree_zero]
      exact hP
    · refine natDegree_lt_natDegree h0 ?_
      have hd : (P.comp (X + C 1)).degree = P.degree := by
        rw [degree_eq_natDegree hR, degree_eq_natDegree (ne_zero_of_natDegree_gt hP), aux_sym_8921]
      have hl : (P.comp (X + C 1)).leadingCoeff = P.leadingCoeff := by
        rw [leadingCoeff, aux_sym_8921, poly_coeff_eq_lem_35]
      exact hd ▸ degree_sub_lt_left hd hR hl
  have : polyDef_153 a a P = C a * (P.comp (X + C 1) - P) := by
    unfold polyDef_153
    ring
  rw [this]
  exact (natDegree_C_mul_le _ _).trans_lt hlt

private theorem poly_eq_zero_lem_18 [CharZero F] {P : F[X]}
    (h : P.comp (X + C 1) = P) : P.natDegree = 0 := by
  have aux_sym_1515 : ∀ k : ℕ, P.eval (k : F) = P.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := congrArg (eval (k : F)) h
      simp only [eval_comp, eval_add, eval_X, eval_C] at hk
      rw [Nat.cast_succ, hk, ih]
  have aux_sym_6647 : P - C (P.eval 0) = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective
      (Nat.cast_injective (R := F))).mono ?_)
    rintro x ⟨k, rfl⟩
    simp [aux_sym_1515 k]
  rw [sub_eq_zero.mp aux_sym_6647, natDegree_C]

private theorem poly_sum_ne_zero_lem [CharZero F] (N : ℕ) :
    ∀ (n : ℕ) (α : Fin n → F) (P : Fin n → F[X]),
      Function.Injective α → (∀ i, α i ≠ 0) → ∑ i, ((P i).natDegree + 1) ≤ N →
      (∀ k < N, expPolySum_2 α P k = 0) → ∀ i, P i = 0 := by
  induction N with
  | zero =>
    intro n α P _ _ hsum _ i
    have := Finset.single_le_sum (f := fun i => (P i).natDegree + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  | succ N ih =>
    intro n α P hα hα0 hsum h_step_17180
    rcases n with _ | m
    · exact fun i => i.elim0
    set a := α (Fin.last m) with ha
    set Q : Fin (m + 1) → F[X] := fun i => polyDef_153 (α i) a (P i) with h_step_49587
    have h_step_24823 : ∀ k < N, expPolySum_2 α Q k = 0 := by
      intro k hk
      rw [h_step_49587, of_poly_lem_283, h_step_17180 (k + 1) (by omega), h_step_17180 k (by omega), mul_zero,
        sub_zero]
    have aux_sym_8036 : ∀ i : Fin m, Q (Fin.castSucc i) = 0 → P (Fin.castSucc i) = 0 := by
      intro i hi
      refine eq_zero_of_poly_lem_32 (fun h => ?_) hi
      exact (Fin.castSucc_lt_last i).ne (hα h)
    rw [Fin.sum_univ_castSucc] at hsum
    by_cases hd : (P (Fin.last m)).natDegree = 0
    · have h_step_21947 : Q (Fin.last m) = 0 := eq_zero_of_poly_lem_39 a hd
      have hsum' : ∑ i : Fin m, ((Q (Fin.castSucc i)).natDegree + 1) ≤ N := by
        have h1 : ∑ i : Fin m, ((Q (Fin.castSucc i)).natDegree + 1) ≤
            ∑ i : Fin m, ((P (Fin.castSucc i)).natDegree + 1) :=
          Finset.sum_le_sum fun i _ => Nat.add_le_add_right (poly_le_lem_181 _ _ _) 1
        omega
      have h_step_50782 : ∀ k < N, expPolySum_2 (α ∘ Fin.castSucc) (Q ∘ Fin.castSucc) k = 0 := by
        intro k hk
        rw [← h_step_24823 k hk]
        simp only [expPolySum_2, Function.comp_apply]
        rw [Fin.sum_univ_castSucc (n := m), h_step_21947, eval_zero, zero_mul, add_zero]
      have hcs : ∀ i : Fin m, P (Fin.castSucc i) = 0 := fun i =>
        aux_sym_8036 i (ih m _ _ (hα.comp (Fin.castSucc_injective m)) (fun i => hα0 _) hsum' h_step_50782 i)
      have h0 := h_step_17180 0 (Nat.succ_pos N)
      simp only [expPolySum_2] at h0
      rw [Fin.sum_univ_castSucc] at h0
      simp only [hcs, eval_zero, Finset.sum_const_zero, zero_add, pow_zero,
        mul_one, Nat.cast_zero] at h0
      have hlast : P (Fin.last m) = 0 := by
        rw [eq_C_of_natDegree_eq_zero hd, coeff_zero_eq_eval_zero, h0, map_zero]
      intro i
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast i => exact hcs i
    · exfalso
      have h_step_39897 : ∑ i, ((Q i).natDegree + 1) ≤ N := by
        rw [Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin m, ((Q (Fin.castSucc i)).natDegree + 1) ≤
            ∑ i : Fin m, ((P (Fin.castSucc i)).natDegree + 1) :=
          Finset.sum_le_sum fun i _ => Nat.add_le_add_right (poly_le_lem_181 _ _ _) 1
        have h2 : (Q (Fin.last m)).natDegree < (P (Fin.last m)).natDegree :=
          poly_lt_lem_15 a (Nat.pos_of_ne_zero hd)
        omega
      have h_step_17208 := ih (m + 1) α Q hα hα0 h_step_39897 h_step_24823 (Fin.last m)
      have hfix : (P (Fin.last m)).comp (X + C 1) = P (Fin.last m) := by
        have : C a * ((P (Fin.last m)).comp (X + C 1) - P (Fin.last m)) = 0 := by
          rw [← h_step_17208, h_step_49587]
          simp only [polyDef_153]
          ring
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd (C_eq_zero.mp h1) (hα0 _)
        · exact sub_eq_zero.mp h1
      exact hd (poly_eq_zero_lem_18 hfix)

theorem aux_lem_21613 : polySumDef_25 := by
  intro F _ _ N n α P hα hα0 hsum h_step_17180
  exact poly_sum_ne_zero_lem N n α P hα hα0 hsum h_step_17180

end aux_sym_5167.AuxNs191.AuxNs380
