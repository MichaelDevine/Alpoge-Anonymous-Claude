module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart81

namespace Corollaries

open Polynomial

variable {k : Type} [Field k]

private noncomputable def coeffSumDef_12 (m : ℕ) (P N D : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (m + 1), C (P.coeff i) * N ^ i * D ^ (m - i)

private lemma coeff_sum_mem_lem_30 {L : Type} [CommRing L] [Algebra k L] (m : ℕ) (P N D : k[X])
    (z : L) : aeval z (coeffSumDef_12 m P N D) =
      ∑ i ∈ Finset.range (m + 1),
        algebraMap k L (P.coeff i) * aeval z N ^ i * aeval z D ^ (m - i) := by
  simp [coeffSumDef_12, map_sum]

private lemma coeff_sum_mem_of_nat_deg_lem_8 {L : Type} [Field L] [Algebra k L] {m : ℕ} {P : k[X]}
    (hP : P.natDegree ≤ m) (x : L) {y : L} (hy : y ≠ 0) :
    ∑ i ∈ Finset.range (m + 1), algebraMap k L (P.coeff i) * x ^ i * y ^ (m - i) =
      y ^ m * aeval (x / y) P := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Algebra.smul_def, div_pow, ← pow_mul_pow_sub y hi']
  field_simp

private lemma coeff_sum_mem_lem_24 {L : Type} [CommRing L] [Algebra k L] (m : ℕ) (P : k[X]) (x : L) :
    ∑ i ∈ Finset.range (m + 1), algebraMap k L (P.coeff i) * x ^ i * (0 : L) ^ (m - i) =
      algebraMap k L (P.coeff m) * x ^ m := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.sum_eq_zero, zero_add]
  intro i hi
  rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)), mul_zero]

private lemma coeff_nat_deg_ne_zero_of_coprime_lem_2 {P Q : k[X]} (h : IsCoprime P Q)
    (hle : Q.natDegree ≤ P.natDegree) :
    P.coeff (max P.natDegree Q.natDegree) ≠ 0 ∨ Q.coeff (max P.natDegree Q.natDegree) ≠ 0 := by
  rw [max_eq_left hle]
  by_cases hP : P = 0
  · subst hP
    have hQ : IsUnit Q := isCoprime_zero_left.mp h
    right
    have h0 : Q.natDegree = 0 := natDegree_eq_zero_of_isUnit hQ
    rw [natDegree_zero, ← h0]
    exact leadingCoeff_ne_zero.mpr hQ.ne_zero
  · exact Or.inl (leadingCoeff_ne_zero.mpr hP)

private lemma coeff_nat_deg_ne_zero_of_coprime_lem_4 {P Q : k[X]} (h : IsCoprime P Q) :
    P.coeff (max P.natDegree Q.natDegree) ≠ 0 ∨ Q.coeff (max P.natDegree Q.natDegree) ≠ 0 := by
  rcases le_total Q.natDegree P.natDegree with hle | hle
  · exact coeff_nat_deg_ne_zero_of_coprime_lem_2 h hle
  · rw [max_comm]
    exact (coeff_nat_deg_ne_zero_of_coprime_lem_2 h.symm hle).symm

private lemma coeff_nat_deg_ne_zero_of_coprime_lem {L : Type} [Field L] [Algebra k L] {P Q : k[X]}
    (h : IsCoprime P Q) {x y : L} (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∑ i ∈ Finset.range (max P.natDegree Q.natDegree + 1),
        algebraMap k L (P.coeff i) * x ^ i * y ^ (max P.natDegree Q.natDegree - i) ≠ 0 ∨
      ∑ i ∈ Finset.range (max P.natDegree Q.natDegree + 1),
        algebraMap k L (Q.coeff i) * x ^ i * y ^ (max P.natDegree Q.natDegree - i) ≠ 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
    rw [coeff_sum_mem_lem_24, coeff_sum_mem_lem_24]
    rcases coeff_nat_deg_ne_zero_of_coprime_lem_4 h with hc | hc
    · exact Or.inl (mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (pow_ne_zero _ hx))
    · exact Or.inr (mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (pow_ne_zero _ hx))
  · rw [coeff_sum_mem_of_nat_deg_lem_8 (le_max_left _ _) x hy,
      coeff_sum_mem_of_nat_deg_lem_8 (le_max_right _ _) x hy]
    rcases aeval_ne_zero_of_isCoprime h (x / y) with hc | hc
    · exact Or.inl (mul_ne_zero (pow_ne_zero _ hy) hc)
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ hy) hc)

private lemma nat_deg_le_lem_250 {m n : ℕ} (P : k[X]) {N D : k[X]}
    (hN : N.natDegree ≤ n) (hD : D.natDegree ≤ n) : (coeffSumDef_12 m P N D).natDegree ≤ m * n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (C (P.coeff i) * N ^ i * D ^ (m - i)).natDegree
      ≤ (C (P.coeff i) * N ^ i).natDegree + (D ^ (m - i)).natDegree := natDegree_mul_le
    _ ≤ i * n + (m - i) * n :=
        add_le_add ((natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le i hN))
          (natDegree_pow_le_of_le _ hD)
    _ = m * n := by rw [← add_mul, Nat.add_sub_cancel' hi']

private lemma coeff_sum_mem_of_nat_deg_lem_26 {m n : ℕ} (P : k[X]) {N D : k[X]} (hN : N.natDegree ≤ n)
    (hD : D.natDegree ≤ n) : (coeffSumDef_12 m P N D).coeff (m * n) =
      ∑ i ∈ Finset.range (m + 1), algebraMap k k (P.coeff i) * N.coeff n ^ i *
        D.coeff n ^ (m - i) := by
  rw [coeffSumDef_12, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hmn : m * n = i * n + (m - i) * n := by rw [← add_mul, Nat.add_sub_cancel' hi']
  rw [mul_assoc, coeff_C_mul, hmn,
    coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le i hN) (natDegree_pow_le_of_le _ hD),
    coeff_pow_of_natDegree_le hN, coeff_pow_of_natDegree_le hD, Algebra.algebraMap_self,
    RingHom.id_apply, mul_assoc]

private lemma nat_deg_eq_of_coprime_lem {K : Type} [Field K] [Algebra k K] {ξ u v : K}
    (hξ : Transcendental k ξ) {P Q P' Q' : k[X]} (h₁ : IsCoprime P Q) (h₂ : IsCoprime P' Q')
    (huv : u ≠ 0 ∨ v ≠ 0) (h : u * aeval ξ Q = v * aeval ξ P)
    (h' : u * aeval ξ Q' = v * aeval ξ P') :
    max P.natDegree Q.natDegree = max P'.natDegree Q'.natDegree := by
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : P * Q' = P' * Q := by
    have h0 : aeval ξ (P * Q' - P' * Q) = 0 := by
      rw [map_sub, map_mul, map_mul]
      rcases huv with hu | core_arithmetic_eq_lem_15176
      · apply mul_left_cancel₀ hu
        linear_combination (aeval ξ P) * h' - (aeval ξ P') * h
      · apply mul_left_cancel₀ core_arithmetic_eq_lem_15176
        linear_combination -(aeval ξ Q') * h + (aeval ξ Q) * h'
    exact sub_eq_zero.mp (transcendental_iff.mp hξ _ h0)
  have d₁ : P ∣ P' := h₁.dvd_of_dvd_mul_right (Dvd.intro _ matrix_linear_eq_of_mvpoly_poly_lem_444)
  have d₂ : P' ∣ P := h₂.dvd_of_dvd_mul_right (Dvd.intro _ matrix_linear_eq_of_mvpoly_poly_lem_444.symm)
  have d₃ : Q ∣ Q' := h₁.symm.dvd_of_dvd_mul_right
    (Dvd.intro_left P' (by rw [mul_comm Q' P, matrix_linear_eq_of_mvpoly_poly_lem_444]))
  have h_step_hyp_28846 : Q' ∣ Q := h₂.symm.dvd_of_dvd_mul_right
    (Dvd.intro_left P (by rw [matrix_linear_eq_of_mvpoly_poly_lem_444, mul_comm]))
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd d₁ d₂)),
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd d₃ h_step_hyp_28846))]

public theorem nat_deg_le_lem_118 : PolyCoprimeNatDegStruct2 := by
  intro k K _ _ _ ξ η u v N D N₁ D₁ N₂ D₂ hξ h_eq_hyp_3928 h_step_hyp_12356 h_step_hyp_53992 huv hη hu₁ hu₂
  have hN : N.natDegree ≤ max N.natDegree D.natDegree := le_max_left _ _
  have hD : D.natDegree ≤ max N.natDegree D.natDegree := le_max_right _ _
  set m := max N₁.natDegree D₁.natDegree
  set n := max N.natDegree D.natDegree
  have hcop : IsCoprime (coeffSumDef_12 m N₁ N D) (coeffSumDef_12 m D₁ N D) := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := k) (K := AlgebraicClosure k) _ _).mpr
      fun z => ?_
    rw [coeff_sum_mem_lem_30, coeff_sum_mem_lem_30]
    exact coeff_nat_deg_ne_zero_of_coprime_lem h_step_hyp_12356 (aeval_ne_zero_of_isCoprime h_eq_hyp_3928 z)
  have IsPolyCoeffNatDegLePred6 : max (coeffSumDef_12 m N₁ N D).natDegree (coeffSumDef_12 m D₁ N D).natDegree =
      m * n := by
    refine le_antisymm (max_le (nat_deg_le_lem_250 _ hN hD)
      (nat_deg_le_lem_250 _ hN hD)) ?_
    have key := coeff_nat_deg_ne_zero_of_coprime_lem (L := k) h_step_hyp_12356 (coeff_nat_deg_ne_zero_of_coprime_lem_4 h_eq_hyp_3928)
    rw [← coeff_sum_mem_of_nat_deg_lem_26 _ hN hD, ← coeff_sum_mem_of_nat_deg_lem_26 _ hN hD] at key
    rcases key with hc | hc
    · exact le_max_of_le_left (le_natDegree_of_ne_zero hc)
    · exact le_max_of_le_right (le_natDegree_of_ne_zero hc)
  have h_ne_zero_hyp_490 : aeval ξ D ≠ 0 := by
    intro h0
    have hD0 : D = 0 := transcendental_iff.mp hξ D h0
    have val_fld_4070 : N = 0 := transcendental_iff.mp hξ N (by rw [← hη, h0, mul_zero])
    rw [hD0, val_fld_4070] at h_eq_hyp_3928
    exact not_isCoprime_zero_zero h_eq_hyp_3928
  have h_step_hyp_15200 : η = aeval ξ N / aeval ξ D := (eq_div_iff h_ne_zero_hyp_490).mpr hη
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : k[X], P.natDegree ≤ m →
      aeval ξ (coeffSumDef_12 m P N D) = aeval ξ D ^ m * aeval η P := by
    intro P hP
    rw [coeff_sum_mem_lem_30, coeff_sum_mem_of_nat_deg_lem_8 hP _ h_ne_zero_hyp_490, h_step_hyp_15200]
  have hu' : u * aeval ξ (coeffSumDef_12 m D₁ N D) = v * aeval ξ (coeffSumDef_12 m N₁ N D) := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12 D₁ (le_max_right _ _), matrix_linear_eq_of_mvpoly_poly_lem_12 N₁ (le_max_left _ _)]
    linear_combination (aeval ξ D ^ m) * hu₁
  rw [nat_deg_eq_of_coprime_lem hξ h_step_hyp_53992 hcop huv hu₂ hu', IsPolyCoeffNatDegLePred6]

end Corollaries
