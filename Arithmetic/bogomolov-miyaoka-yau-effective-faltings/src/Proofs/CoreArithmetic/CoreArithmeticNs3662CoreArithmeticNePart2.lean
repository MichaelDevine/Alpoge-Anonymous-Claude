import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem core_arithmetic_ne_zero_lem_328 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (P : Place k F) {a b : F}
    (ha : a ≠ 0) (hb : P.suppSumProdDef (P.nat_deg_exists_lem a + 1) b) : a + b ≠ 0 ∧ P.nat_deg_exists_lem (a + b) = P.nat_deg_exists_lem a := by
  have IsSumExistsPred28 : P.suppSumProdDef (P.nat_deg_exists_lem a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (P.sum_mem_lem_1812 (by omega) hb)
  have coeff_ne_zero_of_val_lem : a + b ≠ 0 := by
    intro h0
    have hb' : b = -a := eq_neg_of_add_eq_zero_right h0
    rw [hb'] at hb
    rcases hb with h | h
    · exact ha (neg_eq_zero.mp h)
    · rw [P.artin_galois_eq_lem_102 hM] at h
      omega
  refine ⟨coeff_ne_zero_of_val_lem, le_antisymm ?_ ((P.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).mp IsSumExistsPred28)⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : P.suppSumProdDef (P.nat_deg_exists_lem a + 1) (a + b) := Or.inr (by omega)
  have h2 := P.matrix_linear_eq_lem_4472 hM hA h1 hb
  rw [add_sub_cancel_right] at h2
  rcases h2 with h | h
  · exact ha h
  · omega

private theorem core_arithmetic_ne_lem_76 (hU : ArtinGaloisStruct450) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216)
    (S : Finset (Place k F)) (P : Place k F) (hP : P ∈ S) (m : ℕ) :
    ∃ z : F, P.suppSumProdDef m (z - 1) ∧ ∀ Q ∈ S, Q ≠ P → Q.suppSumProdDef m z := by
  obtain ⟨u, hu0, h_supp_sum_mem_hyp_8, h_step_hyp_36160⟩ := hU k F S P hP
  have hw0 : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu0
  have h_eq_hyp_7688 : ((m + 1 : ℕ) : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * P.nat_deg_exists_lem u := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ P.nat_deg_exists_lem u by omega)
      (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
    simpa using this
  have h1P := core_arithmetic_ne_zero_lem_328 hM hA P (one_ne_zero : (1 : F) ≠ 0)
    (b := u ^ (m + 1)) (Or.inr (by rw [P.artin_galois_eq_zero_lem_10 hM, P.artin_galois_eq_lem_18 hM hu0]; omega))
  rw [P.artin_galois_eq_zero_lem_10 hM] at h1P
  refine ⟨1 / (1 + u ^ (m + 1)), ?_, ?_⟩
  · have he : 1 / (1 + u ^ (m + 1)) - 1 = -u ^ (m + 1) / (1 + u ^ (m + 1)) := by
      rw [div_sub_one h1P.1]
      ring
    rw [he]
    refine Or.inr ?_
    rw [P.sum_prod_ne_zero_lem_10 hM (neg_ne_zero.mpr hw0) h1P.1, P.artin_galois_eq_lem_102 hM, h1P.2, P.artin_galois_eq_lem_18 hM hu0]
    push_cast at h_eq_hyp_7688 ⊢
    omega
  · intro Q hQ hQP
    have h_le_hyp_11174 : ((m + 1 : ℕ) : ℤ) * Q.nat_deg_exists_lem u ≤ -((m + 1 : ℕ) : ℤ) := by
      have := mul_le_mul_of_nonneg_left (show Q.nat_deg_exists_lem u ≤ -1 by have := h_step_hyp_36160 Q hQ hQP; omega)
        (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
      simpa using this
    have h_le_hyp_656 := core_arithmetic_ne_zero_lem_328 hM hA Q hw0 (b := 1)
      (Or.inr (by rw [Q.artin_galois_eq_zero_lem_10 hM, Q.artin_galois_eq_lem_18 hM hu0]; omega))
    rw [add_comm] at h_le_hyp_656
    refine Or.inr ?_
    rw [Q.sum_prod_ne_zero_lem_10 hM one_ne_zero h_le_hyp_656.1, Q.artin_galois_eq_zero_lem_10 hM, h_le_hyp_656.2, Q.artin_galois_eq_lem_18 hM hu0]
    push_cast at h_le_hyp_11174 ⊢
    omega

theorem core_arithmetic_eq_lem_23246 : IsArtinGaloisEqPred458 := by
  intro hU hM hA _ _ _ k F _ _ _ _ S h n
  let m : ℕ := ∑ P ∈ S, ∑ Q ∈ S, (n P - P.nat_deg_exists_lem (h Q)).natAbs
  have hm : ∀ P ∈ S, ∀ Q ∈ S, n P ≤ (m : ℤ) + P.nat_deg_exists_lem (h Q) := by
    intro P hP Q hQ
    have h1 : (n P - P.nat_deg_exists_lem (h Q)).natAbs ≤ ∑ Q' ∈ S, (n P - P.nat_deg_exists_lem (h Q')).natAbs :=
      Finset.single_le_sum (f := fun Q' => (n P - P.nat_deg_exists_lem (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hQ
    have h2 : ∑ Q' ∈ S, (n P - P.nat_deg_exists_lem (h Q')).natAbs ≤ m :=
      Finset.single_le_sum (f := fun P' => ∑ Q' ∈ S, (n P' - P'.nat_deg_exists_lem (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hP
    have h3 : ((n P - P.nat_deg_exists_lem (h Q)).natAbs : ℤ) ≤ m := by exact_mod_cast h1.trans h2
    have h4 : n P - P.nat_deg_exists_lem (h Q) ≤ ((n P - P.nat_deg_exists_lem (h Q)).natAbs : ℤ) := Int.le_natAbs
    linarith
  choose! z matrix_linear_eq_lem_13028 hz2 using fun P (hP : P ∈ S) => core_arithmetic_ne_lem_76 hU hM hA S P hP m
  refine ⟨∑ Q ∈ S, z Q * h Q, fun P hP => ?_⟩
  have hsum : ∑ Q ∈ S, z Q * h Q - h P =
      ∑ Q ∈ S, (z Q - if Q = P then 1 else 0) * h Q := by
    simp [sub_mul, Finset.sum_sub_distrib, ite_mul, hP]
  rw [hsum]
  refine P.sum_mem_lem_1008 hA S _ _ (fun Q hQ => ?_)
  have h_step_hyp_31988 : P.suppSumProdDef m (z Q - if Q = P then 1 else 0) := by
    split_ifs with hQP
    · subst hQP
      exact matrix_linear_eq_lem_13028 Q hQ
    · simpa using hz2 Q hQ P hP (Ne.symm hQP)
  exact P.sum_mem_lem_1812 (hm P hP Q hQ) (P.matrix_linear_le_lem_176 hM h_step_hyp_31988 (Or.inr le_rfl))

end Arithmetic2.CoreArithmeticNs3662
