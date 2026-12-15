module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred36

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Finset

section Derivation

variable {K L' Γ : Type*} [Field K] [Field L'] [Algebra L' K]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (D : Derivation L' K K)

private theorem val_le_lem_128 (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (v.map_add _ _).trans (max_le ih (by simp))

private theorem abs_sum_ne_zero_lem_24 (α : K) (n : ℕ) : α * D (α ^ n) = n * α ^ n * D α := by
  rw [Derivation.leibniz_pow]
  rcases n with _ | n
  · simp
  · simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
    ring

private theorem artin_galois_le_of_sum_lem_6 (F : Set K) (l c : ℕ)
    (hF : ∀ a ∈ F, v ((l : K) ^ c * D a) ≤ v a) {α : K} (hα : α ≠ 0) (b : ℕ → K)
    (hb : ∀ i, b i ∈ F) (matrix_linear_eq_of_mvpoly_poly_lem_444 : α ^ l = ∑ i ∈ range l, b i * α ^ i)
    (h_step_hyp_40776 : ∀ i ∈ range l, v (b i * α ^ i) ≤ v (α ^ l))
    (diff_deriv_eq_lem_12 : v (l : K) * v (α ^ l) ≤
      v ((l : K) * α ^ l - ∑ i ∈ range l, (i : K) * b i * α ^ i)) :
    v ((l : K) ^ (c + 1) * D α) ≤ v α := by
  set E := (l : K) * α ^ l - ∑ i ∈ range l, (i : K) * b i * α ^ i with hE
  have h_eq_hyp_322 : E * D α = α * ∑ i ∈ range l, α ^ i * D (b i) := by
    have h1 := congrArg (fun y => α * D y) matrix_linear_eq_of_mvpoly_poly_lem_444
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, mul_add, Finset.mul_sum] at h1
    rw [abs_sum_ne_zero_lem_24] at h1
    have h2 : ∀ i ∈ range l, α * (b i * D (α ^ i)) = (i : K) * b i * α ^ i * D α := by
      intro i _
      rw [← mul_assoc, mul_comm α, mul_assoc, abs_sum_ne_zero_lem_24]
      ring
    rw [Finset.sum_congr rfl fun i hi => by rw [h2 i hi]] at h1
    rw [hE, sub_mul, h1, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsum : v ((l : K) ^ c * ∑ i ∈ range l, α ^ i * D (b i)) ≤ v (α ^ l) := by
    rw [Finset.mul_sum]
    refine v.map_sum_le fun i hi => ?_
    calc v ((l : K) ^ c * (α ^ i * D (b i))) = v (α ^ i) * v ((l : K) ^ c * D (b i)) := by
          rw [mul_left_comm, v.map_mul]
      _ ≤ v (α ^ i) * v (b i) := mul_le_mul' le_rfl (hF _ (hb i))
      _ = v (b i * α ^ i) := by rw [v.map_mul, mul_comm]
      _ ≤ v (α ^ l) := h_step_hyp_40776 i hi
  have hpos : 0 < v (α ^ l) := by
    rw [zero_lt_iff]; exact (v.ne_zero_iff).2 (pow_ne_zero _ hα)
  have h_eq_hyp_1326 : v ((l : K) ^ (c + 1) * D α) * v (α ^ l) ≤ v α * v (α ^ l) := by
    calc v ((l : K) ^ (c + 1) * D α) * v (α ^ l)
        = v ((l : K) ^ c * D α) * (v (l : K) * v (α ^ l)) := by
          rw [pow_succ, v.map_mul, v.map_mul, v.map_mul]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ v ((l : K) ^ c * D α) * v E := mul_le_mul' le_rfl diff_deriv_eq_lem_12
      _ = v α * v ((l : K) ^ c * ∑ i ∈ range l, α ^ i * D (b i)) := by
          rw [← v.map_mul, ← v.map_mul]
          congr 1
          linear_combination (↑l ^ c : K) * h_eq_hyp_322
      _ ≤ v α * v (α ^ l) := mul_le_mul' le_rfl hsum
  exact (mul_le_mul_iff_left₀ hpos).1 h_eq_hyp_1326

private theorem artin_galois_le_of_sum_lem_18 (F : Set K) (l c : ℕ) (hl : v (l : K) ≤ 1)
    (hF : ∀ a ∈ F, v ((l : K) ^ c * D a) ≤ v a) {α : K} (hα : α ≠ 0)
    (h_step_hyp_34138 : v ((l : K) ^ (c + 1) * D α) ≤ v α) (y : K) (a : ℕ → K) (ha : ∀ i, a i ∈ F)
    (hy : y = ∑ i ∈ range l, a i * α ^ i) (h_abs_hyp_36 : ∀ i ∈ range l, v (a i * α ^ i) ≤ v y) :
    v ((l : K) ^ (c + 1) * D y) ≤ v y := by
  have h_eq_hyp_322 : α * ((l : K) ^ (c + 1) * D y) = ∑ i ∈ range l,
      (α * ((l : K) * (α ^ i * ((l : K) ^ c * D (a i)))) +
        (i : K) * (a i * α ^ i) * ((l : K) ^ (c + 1) * D α)) := by
    rw [hy, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h := abs_sum_ne_zero_lem_24 D α i
    linear_combination (↑l ^ (c + 1) * a i) * h
  have h_eq_hyp_1326 : v α * v ((l : K) ^ (c + 1) * D y) ≤ v α * v y := by
    rw [← v.map_mul, h_eq_hyp_322]
    refine v.map_sum_le fun i hi => (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [v.map_mul, v.map_mul, v.map_mul]
      refine mul_le_mul' le_rfl ?_
      calc v (l : K) * (v (α ^ i) * v ((l : K) ^ c * D (a i))) ≤ 1 * (v (α ^ i) * v (a i)) :=
            mul_le_mul' hl (mul_le_mul' le_rfl (hF _ (ha i)))
        _ = v (a i * α ^ i) := by rw [one_mul, v.map_mul, mul_comm]
        _ ≤ v y := h_abs_hyp_36 i hi
    · rw [v.map_mul, v.map_mul, mul_comm (v α)]
      calc v (i : K) * v (a i * α ^ i) * v ((l : K) ^ (c + 1) * D α) ≤ 1 * v y * v α :=
            mul_le_mul' (mul_le_mul' (val_le_lem_128 v i) (h_abs_hyp_36 i hi)) h_step_hyp_34138
        _ = v y * v α := by rw [one_mul]
  have hpos : 0 < v α := zero_lt_iff.2 ((v.ne_zero_iff).2 hα)
  rw [mul_comm (v α), mul_comm (v α)] at h_eq_hyp_1326
  exact (mul_le_mul_iff_left₀ hpos).1 h_eq_hyp_1326

end Derivation

section Generator

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem val_sum_mem_of_prime_lem (l : ℕ) (hl : l.Prime)
    (F M : IntermediateField L' K) (O : ValuationSubring K) {α : K} (h_dvd_hyp_226 : α ∈ M)
    (h_mem_hyp_2074 : ∀ y ∈ M, ∃ a : ℕ → K, (∀ i, a i ∈ F) ∧ y = ∑ i ∈ range l, a i * α ^ i)
    (h_step_hyp_7524 : ∀ a : ℕ → K, (∀ i, a i ∈ F) → ∀ j ∈ range l,
      O.valuation (a j * α ^ j) ≤ O.valuation (∑ i ∈ range l, a i * α ^ i)) :
    ∃ b : ℕ → K, (∀ i, b i ∈ F) ∧ α ^ l = ∑ i ∈ range l, b i * α ^ i ∧
      (∀ i ∈ range l, O.valuation (b i * α ^ i) ≤ O.valuation (α ^ l)) ∧
      O.valuation (l : K) * O.valuation (α ^ l) ≤
        O.valuation ((l : K) * α ^ l - ∑ i ∈ range l, (i : K) * b i * α ^ i) ∧
      ∀ y ∈ M, ∃ a : ℕ → K, (∀ i, a i ∈ F) ∧ y = ∑ i ∈ range l, a i * α ^ i ∧
        ∀ i ∈ range l, O.valuation (a i * α ^ i) ≤ O.valuation y := by
  obtain ⟨b, hb, matrix_linear_eq_of_mvpoly_poly_lem_444⟩ := h_mem_hyp_2074 _ (pow_mem h_dvd_hyp_226 l)
  set v := O.valuation
  have h_step_hyp_40776 : ∀ i ∈ range l, v (b i * α ^ i) ≤ v (α ^ l) := fun i hi => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_444]; exact h_step_hyp_7524 b hb i hi
  have polynomial_rings_eq_lem_496 : v (α ^ l) ≤ v (b 0) := by
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by have := hl.one_lt; omega⟩
    set a' : ℕ → K := fun j => if j = m then 1 else -b (j + 1) with ha'
    have h_mem_hyp_404 : ∀ j, a' j ∈ F := fun j => by
      simp only [ha']
      split_ifs
      · exact F.one_mem
      · exact F.neg_mem (hb _)
    have hw : ∑ j ∈ range (m + 1), a' j * α ^ j =
        ∑ j ∈ range m, -b (j + 1) * α ^ j + α ^ m := by
      rw [Finset.sum_range_succ]
      simp only [ha', ↓reduceIte, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≠ m := by simp at hj; omega
      simp [hjm]
    have hS : α * ∑ j ∈ range m, -b (j + 1) * α ^ j =
        -∑ j ∈ range m, b (j + 1) * α ^ (j + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hp := matrix_linear_eq_of_mvpoly_poly_lem_444
    rw [Finset.sum_range_succ', pow_zero, mul_one] at hp
    have h_sum_mem_hyp_64 : α * ∑ j ∈ range (m + 1), a' j * α ^ j = b 0 := by
      rw [hw]
      linear_combination hS + hp
    have hm := h_step_hyp_7524 a' h_mem_hyp_404 m (Finset.self_mem_range_succ m)
    simp only [ha', ↓reduceIte, one_mul] at hm
    calc v (α ^ (m + 1)) = v α * v (α ^ m) := by rw [pow_succ, v.map_mul, mul_comm]
      _ ≤ v α * v (∑ j ∈ range (m + 1), a' j * α ^ j) := mul_le_mul' le_rfl hm
      _ = v (b 0) := by rw [← v.map_mul, h_sum_mem_hyp_64]
  refine ⟨b, hb, matrix_linear_eq_of_mvpoly_poly_lem_444, h_step_hyp_40776, ?_, fun y hy => ?_⟩
  · have hE : (l : K) * α ^ l - ∑ i ∈ range l, (i : K) * b i * α ^ i =
        ∑ i ∈ range l, ((l : K) - i) * b i * α ^ i := by
      conv_lhs => rw [matrix_linear_eq_of_mvpoly_poly_lem_444]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hmem : ∀ i, ((l : K) - i) * b i ∈ F := fun i =>
      F.mul_mem (F.sub_mem (F.natCast_mem l) (F.natCast_mem i)) (hb i)
    have h0 := h_step_hyp_7524 (fun i => ((l : K) - i) * b i) hmem 0
      (Finset.mem_range.2 hl.pos)
    rw [hE]
    simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one] at h0
    calc v (l : K) * v (α ^ l) ≤ v (l : K) * v (b 0) := mul_le_mul' le_rfl polynomial_rings_eq_lem_496
      _ = v ((l : K) * b 0) := (v.map_mul _ _).symm
      _ ≤ _ := h0
  · obtain ⟨a, ha, hya⟩ := h_mem_hyp_2074 y hy
    exact ⟨a, ha, hya, fun i hi => by rw [hya]; exact h_step_hyp_7524 a ha i hi⟩

end Generator

private theorem val_iff_lem_222 {L' K : Type} [Field L'] [Field K] [Algebra L' K]
    (O : ValuationSubring K) (D : Derivation L' K K) (t : K) {y : K} (hy : y ≠ 0) :
    t * (y⁻¹ * D y) ∈ O ↔ O.valuation (t * D y) ≤ O.valuation y := by
  have hpos : 0 < O.valuation y := zero_lt_iff.2 ((O.valuation.ne_zero_iff).2 hy)
  rw [← O.valuation_le_one_iff, show t * (y⁻¹ * D y) = t * D y / y by ring, map_div₀,
    div_le_one₀ hpos]

def IsFinrankPrimeSumExistsPred : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → IntermediateField.relfinrank F M = l →
    ∃ α ∈ M, α ≠ 0 ∧
      (∀ y ∈ M, ∃ a : ℕ → K, (∀ i, a i ∈ F) ∧ y = ∑ i ∈ range l, a i * α ^ i) ∧
      ∀ a : ℕ → K, (∀ i, a i ∈ F) → ∀ j ∈ range l,
        O.valuation (a j * α ^ j) ≤ O.valuation (∑ i ∈ range l, a i * α ^ i)

def IsArtinGaloisEqPred2110 : Prop :=
  ArtinGaloisStruct186 → IsFinrankPrimeSumExistsPred

def IsArtinGaloisEqPred2146 : Prop := IsFinrankPrimeSumExistsPred → IsFinrankPrimeLePred

theorem val_le_lem_140 : IsArtinGaloisEqPred2146 := by
  intro hP L' K _ _ _ _ l c hl F M O h_le_hyp_9956 h_step_hyp_16378 h_step_hyp_30418 hrank h_mem_hyp_4050 _ D _ _ supp_coeff_le_of_mvpoly_poly_lem_80
  have hF : ∀ a ∈ (F : Set K), O.valuation ((l : K) ^ c * D a) ≤ O.valuation a := by
    intro a ha
    by_cases h0 : a = 0
    · simp [h0]
    · exact (val_iff_lem_222 O D _ h0).1 (supp_coeff_le_of_mvpoly_poly_lem_80 a ha h0)
  have hlv : O.valuation (l : K) ≤ 1 := (O.valuation_le_one_iff _).2 h_mem_hyp_4050
  obtain ⟨α, h_dvd_hyp_226, hα, h_mem_hyp_2074, h_step_hyp_7524⟩ := hP L' K l hl F M O h_le_hyp_9956 h_step_hyp_16378 h_step_hyp_30418 hrank
  obtain ⟨b, hb, matrix_linear_eq_of_mvpoly_poly_lem_444, h_step_hyp_40776, diff_deriv_eq_lem_12, matrix_linear_eq_lem_5150⟩ :=
    val_sum_mem_of_prime_lem l hl F M O h_dvd_hyp_226 h_mem_hyp_2074 h_step_hyp_7524
  have h_step_hyp_34138 := artin_galois_le_of_sum_lem_6 O.valuation D (F : Set K) l c hF hα b hb matrix_linear_eq_of_mvpoly_poly_lem_444
    h_step_hyp_40776 diff_deriv_eq_lem_12
  intro y hy hy0
  obtain ⟨a, ha, hya, h_abs_hyp_36⟩ := matrix_linear_eq_lem_5150 y hy
  exact (val_iff_lem_222 O D _ hy0).2 (artin_galois_le_of_sum_lem_18 O.valuation D
    (F : Set K) l c hlv hF hα h_step_hyp_34138 y a ha hya h_abs_hyp_36)

end Arithmetic2.AbelianHeights
