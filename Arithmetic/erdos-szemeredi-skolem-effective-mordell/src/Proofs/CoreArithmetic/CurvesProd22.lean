module

public import Proofs.CoreArithmetic.CurvesMatrixLinearNs364

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace CoreArithmeticNs2260

open Polynomial CoreArithmeticNs2480 Finset

variable {L α : Type} [Field L] [DecidableEq α] (s : Finset α) (a w : α → L)

def prodDef_22 : L[X] := ∏ p ∈ s, (X - C (a p))

def prodDef_76 (p : α) : L[X] := ∏ q ∈ s.erase p, (X - C (a q))

def sumDef_24 : L[X] := ∑ p ∈ s, C (w p) * prodDef_76 s a p

def matrixMatrixDef_18 (j : ℕ) : L := ∑ p ∈ s, w p * a p ^ j

omit [DecidableEq α] in
theorem card_nat_deg_eq_lem_6 : (prodDef_22 s a).natDegree = s.card := by
  rw [prodDef_22, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

omit [DecidableEq α] in
theorem core_arithmetic_mem_lem_450 : (prodDef_22 s a).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem card_mem_lem_12 {p : α} (hp : p ∈ s) : (X - C (a p)) * prodDef_76 s a p = prodDef_22 s a :=
  mul_prod_erase s (fun q => X - C (a q)) hp

theorem card_nat_deg_eq_lem_20 {p : α} (hp : p ∈ s) (c : L) : MatrixLinearNs364 (C c * prodDef_76 s a p) 1 s.card := by
  right
  have h1 : (prodDef_76 s a p).natDegree = s.card - 1 := by
    rw [prodDef_76, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [card_erase_of_mem hp]
  have h2 := natDegree_C_mul_le c (prodDef_76 s a p)
  have h3 := card_pos.2 ⟨p, hp⟩
  omega

theorem card_sum_mem_lem_12 : MatrixLinearNs364 (sumDef_24 s a w) 1 s.card :=
  MatrixLinearNs364.core_arithmetic_prop_lem_8 _ _ fun _ hp => card_nat_deg_eq_lem_20 s a hp _

theorem sum_mem_lem_1966 (J : ℕ) : X ^ J * sumDef_24 s a w =
    prodDef_22 s a * ∑ i ∈ range J, C (matrixMatrixDef_18 s a w (J - 1 - i)) * X ^ i +
      sumDef_24 s a (fun p => w p * a p ^ J) := by
  have hg : ∀ p ∈ s, X ^ J * (C (w p) * prodDef_76 s a p) = prodDef_22 s a *
      (C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i)) + C (w p * a p ^ J) * prodDef_76 s a p := by
    intro p hp
    have e := Commute.geom_sum₂_mul (Commute.all (X : L[X]) (C (a p))) J
    rw [← card_mem_lem_12 s a hp, map_mul, map_pow]
    linear_combination (-(C (w p) * prodDef_76 s a p)) * e
  have hsum : ∑ p ∈ s, C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i) =
      ∑ i ∈ range J, C (matrixMatrixDef_18 s a w (J - 1 - i)) * X ^ i := by
    simp only [matrixMatrixDef_18, mul_sum, map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
    rw [map_mul, map_pow]
    ring
  rw [sumDef_24, mul_sum, sum_congr rfl hg, sum_add_distrib, ← mul_sum, hsum, sumDef_24]

theorem abs_eq_lem_596 {F : L[X]} {J d n : ℕ} (h : MatrixLinearNs364 F (J + d) n) : MatrixLinearNs364 (X ^ J * F) d n := by
  rcases h with rfl | h
  · simp [core_arithmetic_le_lem_804]
  · right
    have := natDegree_mul_le (p := (X : L[X]) ^ J) (q := F)
    rw [natDegree_X_pow] at this
    omega

theorem card_prop_lem_74 (d : ℕ) (h : ∀ j, j + 1 < d → matrixMatrixDef_18 s a w j = 0) :
    MatrixLinearNs364 (sumDef_24 s a w) d s.card := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · exact (card_sum_mem_lem_12 s a w).mono (by omega) le_rfl
  have e := sum_mem_lem_1966 s a w (d - 1)
  rw [sum_eq_zero fun i hi => by rw [h _ (by simp at hi; omega), map_zero, zero_mul], mul_zero, zero_add] at e
  rcases eq_or_ne (sumDef_24 s a w) 0 with h0 | h0
  · exact Or.inl h0
  right
  rcases card_sum_mem_lem_12 s a (fun p => w p * a p ^ (d - 1)) with h1 | h1
  · exact absurd (e.trans h1) (mul_ne_zero (pow_ne_zero _ X_ne_zero) h0)
  · rw [← e, natDegree_mul (pow_ne_zero _ X_ne_zero) h0, natDegree_X_pow] at h1
    omega

theorem core_arithmetic_eq_zero_of_card_lem_2 (d : ℕ) (hF : MatrixLinearNs364 (sumDef_24 s a w) d s.card) (j : ℕ) (hj : j + 1 < d) :
    matrixMatrixDef_18 s a w j = 0 := by
  set J := d - 1
  set G : L[X] := ∑ i ∈ range J, C (matrixMatrixDef_18 s a w (J - 1 - i)) * X ^ i
  have e := sum_mem_lem_1966 s a w J
  have h_eq_hyp_5914 : MatrixLinearNs364 (prodDef_22 s a * G) 1 s.card := by
    rw [eq_sub_of_add_eq e.symm]
    exact (abs_eq_lem_596 (hF.mono (by omega) le_rfl)).core_arithmetic_prop_lem_12 (card_sum_mem_lem_12 s a _)
  have hG : G = 0 := by
    by_contra hG
    rcases h_eq_hyp_5914 with h | h
    · exact mul_ne_zero (core_arithmetic_mem_lem_450 s a).ne_zero hG h
    · rw [natDegree_mul (core_arithmetic_mem_lem_450 s a).ne_zero hG, card_nat_deg_eq_lem_6] at h
      omega
  have hc := congrArg (fun q => coeff q (J - 1 - j)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [sum_eq_single (J - 1 - j) (fun b _ hb => if_neg (Ne.symm hb)) (fun hn => by simp at hn; omega),
    if_pos rfl] at hc
  rwa [show J - 1 - (J - 1 - j) = j by omega] at hc

end CoreArithmeticNs2260
end Corollaries.Curves
