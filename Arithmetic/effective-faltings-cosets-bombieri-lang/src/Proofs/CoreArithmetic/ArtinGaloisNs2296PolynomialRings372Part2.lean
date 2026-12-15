module
public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableCoeffNat

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset

private def polynomialRingsDef_372 (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k

private def primeProdDef_6 (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, polynomialRingsDef_372 f k p

private theorem prime_le_lem_110 (f : ℤ[X]) (q : ℕ) : absDef_74 f q ≤ q := by
  unfold absDef_74
  exact (card_filter_le _ _).trans (card_range q).le

private theorem core_arithmetic_le_of_prime_lem_40 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k ∧
      (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).2 ?_⟩
  have := prime_le_lem_110 f (p ^ k)
  exact_mod_cast this

private theorem core_arithmetic_le_of_prime_lem_58 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ polynomialRingsDef_372 f k p :=
  sub_nonneg.2 (core_arithmetic_le_of_prime_lem_40 f k hp).2

private theorem core_arithmetic_le_of_prime_lem_54 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    polynomialRingsDef_372 f k p ≤ 1 :=
  sub_le_self _ (core_arithmetic_le_of_prime_lem_40 f k hp).1

private theorem core_arithmetic_le_of_prime_lem_38 (f : ℤ[X]) {k p r : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hr : absDef_74 f (p ^ k) ≤ r) :
    (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ r * ((p : ℝ) ^ 2)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hpk : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hk
  rw [← div_eq_mul_inv]
  calc (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ (r : ℝ) / (p : ℝ) ^ k := by
        gcongr
    _ ≤ (r : ℝ) / (p : ℝ) ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp2 hpk

private theorem sum_prod_le_lem_46 (s : Finset ℕ) (x : ℕ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  revert h0 h1
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih h0 h1
  rw [sum_insert ha, prod_insert ha]
  have hs0 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
  have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi))
    (fun i hi => h1 i (mem_insert_of_mem hi))
  have ha0 := h0 a (mem_insert_self a s)
  have polynomial_rings_lt_lem_106 := h1 a (mem_insert_self a s)
  nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 polynomial_rings_lt_lem_106), mul_nonneg ha0 hs0]

private theorem core_arithmetic_le_lem_5338 (f : ℤ[X]) (k z : ℕ) :
    0 ≤ primeProdDef_6 f k z ∧ primeProdDef_6 f k z ≤ 1 :=
  ⟨prod_nonneg fun _ hp => core_arithmetic_le_of_prime_lem_58 f k (mem_filter.1 hp).2,
    prod_le_one₀ (fun _ hp => core_arithmetic_le_of_prime_lem_58 f k (mem_filter.1 hp).2)
      fun _ hp => core_arithmetic_le_of_prime_lem_54 f k (mem_filter.1 hp).2⟩

private theorem core_arithmetic_le_lem_730 (f : ℤ[X]) (k : ℕ) {z w : ℕ} (h : z ≤ w) :
    primeProdDef_6 f k w ≤ primeProdDef_6 f k z := by
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ (range (w + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  unfold primeProdDef_6
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun _ hp => ?_) (prod_le_one₀ (fun _ hp => ?_)
    fun _ hp => ?_)
  · exact core_arithmetic_le_of_prime_lem_58 f k (mem_filter.1 hp).2
  · exact core_arithmetic_le_of_prime_lem_58 f k (mem_filter.1 (mem_sdiff.1 hp).1).2
  · exact core_arithmetic_le_of_prime_lem_54 f k (mem_filter.1 (mem_sdiff.1 hp).1).2

private theorem sum_le_lem_20 (z : ℕ) (hz : 1 ≤ z) {w : ℕ} (hzw : z ≤ w) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ - (w : ℝ)⁻¹ := by
  induction w, hzw using Nat.le_induction with
  | base => simp
  | succ n h_mem_hyp_3560 ih =>
    rw [sum_Ioc_succ_top h_mem_hyp_3560]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hz.trans h_mem_hyp_3560
    have core_arithmetic_exists_lem_630 : ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (by positivity)
        (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private theorem sum_le_lem_584 (z : ℕ) (hz : 1 ≤ z) (w : ℕ) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ := by
  rcases le_total z w with hzw | hwz
  · have := sum_le_lem_20 z hz hzw
    have : (0 : ℝ) ≤ (w : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    linarith
  · rw [Ioc_eq_empty_of_le hwz, sum_empty]
    exact inv_nonneg.2 (Nat.cast_nonneg _)

theorem core_arithmetic_eq_lem_23768 : IsLinearRecurrenceEqPred106 := by
  intro hB hR f hf H hH k hk z hz
  obtain ⟨u, v, D, hD0, h_prod_le_hyp_10, hUV⟩ := hB f hf H hH
  set d := f.natDegree
  have h_nat_deg_hyp_28 : D.natAbs ≤ coreArithmeticDef_728 d H := by
    rw [Int.abs_eq_natAbs] at h_prod_le_hyp_10
    exact_mod_cast h_prod_le_hyp_10
  have hD1 : 1 ≤ D.natAbs := Int.natAbs_pos.2 hD0
  have matrix_linear_eq_lem_13028 : 1 ≤ z := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast matrix_linear_eq_lem_13028
  have h_norm_lt_hyp_44 : (0 : ℝ) ≤ (d : ℝ) / z := div_nonneg (Nat.cast_nonneg _) hzpos.le
  change 0 ≤ primeProdDef_6 f k z - ⨅ w : ℕ, primeProdDef_6 f k w ∧
    primeProdDef_6 f k z - ⨅ w : ℕ, primeProdDef_6 f k w ≤ (d : ℝ) / z
  have hbdd : BddBelow (Set.range (primeProdDef_6 f k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (core_arithmetic_le_lem_5338 f k w).1
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ w, primeProdDef_6 f k z - (d : ℝ) / z ≤ primeProdDef_6 f k w := by
    intro w
    rcases le_total w z with hwz | hzw
    · have := core_arithmetic_le_lem_730 f k hwz
      linarith
    set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ z) with hT
    have hsplit : primeProdDef_6 f k w =
        primeProdDef_6 f k z * ∏ p ∈ T, polynomialRingsDef_372 f k p := by
      unfold primeProdDef_6
      rw [← prod_filter_mul_prod_filter_not ((range (w + 1)).filter Nat.Prime)
        (fun p => p ≤ z)]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, hpz⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hpz, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
    have h_prime_mem_hyp_4 : ∀ p ∈ T, p.Prime ∧ z < p ∧ p ≤ w := by
      intro p hp
      rw [hT, mem_filter, mem_filter, mem_range] at hp
      exact ⟨hp.1.2, by omega, by omega⟩
    have h_eq_hyp_4880 : ∀ p ∈ T, (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        d * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      obtain ⟨hpp, hpz, _⟩ := h_prime_mem_hyp_4 p hp
      have h_nat_deg_hyp : ¬ (p : ℤ) ∣ D := by
        intro hdvd
        have := Nat.le_of_dvd (Int.natAbs_pos.2 hD0) (Int.ofNat_dvd_left.1 hdvd)
        omega
      exact core_arithmetic_le_of_prime_lem_38 f hk hpp (hR f u v D p k hpp (by omega) hUV h_nat_deg_hyp)
    have hsum : ∑ p ∈ T, (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        (d : ℝ) / z := by
      calc ∑ p ∈ T, (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k
          ≤ ∑ p ∈ T, (d : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum h_eq_hyp_4880
        _ ≤ ∑ i ∈ Ioc z w, (d : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
          obtain ⟨_, h1, h2⟩ := h_prime_mem_hyp_4 p hp
          exact mem_Ioc.2 ⟨h1, h2⟩
        _ = (d : ℝ) * ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ (d : ℝ) * (z : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_le_lem_584 z matrix_linear_eq_lem_13028 w) (Nat.cast_nonneg _)
        _ = (d : ℝ) / z := (div_eq_mul_inv _ _).symm
    have mvpoly_poly_tot_deg_le_lem_206 : 1 - (d : ℝ) / z ≤ ∏ p ∈ T, polynomialRingsDef_372 f k p := by
      have := sum_prod_le_lem_46 T
        (fun p => (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k)
        (fun p hp => (core_arithmetic_le_of_prime_lem_40 f k (h_prime_mem_hyp_4 p hp).1).1)
        (fun p hp => (core_arithmetic_le_of_prime_lem_40 f k (h_prime_mem_hyp_4 p hp).1).2)
      unfold polynomialRingsDef_372
      linarith
    obtain ⟨hP0, hP1⟩ := core_arithmetic_le_lem_5338 f k z
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left mvpoly_poly_tot_deg_le_lem_206 hP0
    have h2 : primeProdDef_6 f k z * ((d : ℝ) / z) ≤ (d : ℝ) / z :=
      mul_le_of_le_one_left h_norm_lt_hyp_44 hP1
    nlinarith
  refine ⟨sub_nonneg.2 (ciInf_le hbdd z), ?_⟩
  have := le_ciInf polynomial_rings_le_of_mvpoly_poly_lem_152
  linarith

end Corollaries.ArtinGaloisNs2296
