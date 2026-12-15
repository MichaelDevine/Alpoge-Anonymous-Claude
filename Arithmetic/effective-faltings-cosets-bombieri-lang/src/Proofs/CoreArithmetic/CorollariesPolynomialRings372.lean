module
public import Proofs.LinearRecurrence.CorollariesSeparableLePred6

public section

noncomputable section

namespace Corollaries

open Polynomial Finset

private def polynomialRingsDef_372 (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k

private def primeProdDef_6 (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, polynomialRingsDef_372 f k p

private theorem core_arithmetic_prop_lem_2682 (f : ℤ[X]) (k : ℕ) :
    primeProdDef_2 f k = ⨅ z : ℕ, primeProdDef_6 f k z := rfl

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

private theorem core_arithmetic_eq_zero_of_prime_lem_6 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∀ m : ℤ, (p : ℤ) ^ k ∣ f.eval m) : polynomialRingsDef_372 f k p = 0 := by
  have h_card_hyp_132 : absDef_74 f (p ^ k) = p ^ k := by
    unfold absDef_74
    rw [filter_true_of_mem fun m _ => by rw [Nat.cast_pow]; exact h _, card_range]
  have coeff_ne_zero_of_val_lem : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  unfold polynomialRingsDef_372
  rw [h_card_hyp_132, Nat.cast_pow, div_self coeff_ne_zero_of_val_lem, sub_self]

private theorem core_arithmetic_lt_of_prime_lem_6 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) : 0 < polynomialRingsDef_372 f k p := by
  obtain ⟨m, hm⟩ := h
  have hq : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  set q : ℤ := ((p ^ k : ℕ) : ℤ) with h_step_hyp_4582
  have hr0 : 0 ≤ m % q := Int.emod_nonneg m hq.ne'
  have hrq : m % q < q := Int.emod_lt_of_pos m hq
  have h_dvd_hyp_104 : ¬ q ∣ f.eval (m % q) := by
    intro hd
    have h1 : q ∣ m - m % q := (Int.mod_modEq m q).dvd
    have h2 : q ∣ f.eval m - f.eval (m % q) := h1.trans (sub_dvd_eval_sub m (m % q) f)
    have h3 := dvd_add h2 hd
    rw [sub_add_cancel] at h3
    exact hm (by rw [h_step_hyp_4582, Nat.cast_pow] at h3; exact h3)
  have hlt : absDef_74 f (p ^ k) < p ^ k := by
    unfold absDef_74
    refine (card_lt_card (filter_ssubset.2 ⟨(m % q).toNat, ?_, ?_⟩)).trans_eq (card_range _)
    · rw [mem_range]; omega
    · rw [Int.toNat_of_nonneg hr0]; exact h_dvd_hyp_104
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  unfold polynomialRingsDef_372
  rw [sub_pos, div_lt_one hpos]
  exact_mod_cast hlt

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

private theorem core_arithmetic_le_lem_730 (f : ℤ[X]) (k : ℕ) {z w : ℕ} (h : z ≤ w) :
    primeProdDef_6 f k w ≤ primeProdDef_6 f k z := by
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ (range (w + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  unfold primeProdDef_6
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun p hp => ?_) (prod_le_one₀ (fun p hp => ?_)
    fun p hp => ?_)
  · exact core_arithmetic_le_of_prime_lem_58 f k (mem_filter.1 hp).2
  · exact core_arithmetic_le_of_prime_lem_58 f k (mem_filter.1 (mem_sdiff.1 hp).1).2
  · exact core_arithmetic_le_of_prime_lem_54 f k (mem_filter.1 (mem_sdiff.1 hp).1).2

theorem core_arithmetic_le_lem_988 : IsLinearRecurrenceEqPred178 := by
  intro hB hR f hf k hk
  have hnn : ∀ z, 0 ≤ primeProdDef_6 f k z := fun z =>
    prod_nonneg fun p hp => core_arithmetic_le_of_prime_lem_58 f k (mem_filter.1 hp).2
  have hbdd : BddBelow (Set.range (primeProdDef_6 f k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hnn z
  rw [core_arithmetic_prop_lem_2682]
  constructor
  · intro hpos p hp
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have witt_subspace_eq_zero_lem_174 : primeProdDef_6 f k p = 0 :=
      prod_eq_zero (mem_filter.2 ⟨mem_range.2 (by omega), hp⟩)
        (core_arithmetic_eq_zero_of_prime_lem_6 f k hp core_arithmetic_eq_lem_7230)
    have hle := ciInf_le hbdd p
    linarith
  · intro core_arithmetic_eq_lem_7230
    obtain ⟨u, v, D, hD, hUV⟩ := hB ℤ ℚ f (by rwa [algebraMap_int_eq])
    set r := f.natDegree
    set N := D.natAbs + 4 * r + 4 with hN
    have h_step_hyp_19782 : ∀ p ∈ ((range (N + 1)).filter Nat.Prime), 0 < polynomialRingsDef_372 f k p :=
      fun p hp => core_arithmetic_lt_of_prime_lem_6 f k (mem_filter.1 hp).2 (core_arithmetic_eq_lem_7230 p (mem_filter.1 hp).2)
    have hA : 0 < primeProdDef_6 f k N := prod_pos h_step_hyp_19782
    have hbound : ∀ z, primeProdDef_6 f k N / 2 ≤ primeProdDef_6 f k z := by
      intro z
      refine le_trans ?_ (core_arithmetic_le_lem_730 f k (le_max_left z N))
      set w := max z N with hw
      set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ N) with hT
      have h_deg_tot_deg_le_hyp : N ≤ w := le_max_right z N
      have hsplit : primeProdDef_6 f k w =
          primeProdDef_6 f k N * ∏ p ∈ T, polynomialRingsDef_372 f k p := by
        unfold primeProdDef_6
        rw [← prod_filter_mul_prod_filter_not ((range (w + 1)).filter Nat.Prime)
          (fun p => p ≤ N)]
        congr 1
        refine prod_congr ?_ fun _ _ => rfl
        ext p
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨⟨_, hp⟩, h_dvd_hyp_62⟩; exact ⟨by omega, hp⟩
        · rintro ⟨h_dvd_hyp_62, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
      have h_prime_mem_hyp_4 : ∀ p ∈ T, p.Prime ∧ N < p ∧ p < w + 1 := by
        intro p hp
        rw [hT, mem_filter, mem_filter, mem_range] at hp
        exact ⟨hp.1.2, by omega, hp.1.1⟩
      have h_eq_hyp_4880 : ∀ p ∈ T, (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
          r * ((p : ℝ) ^ 2)⁻¹ := by
        intro p hp
        obtain ⟨hpp, h_dvd_hyp_62, _⟩ := h_prime_mem_hyp_4 p hp
        have h_nat_deg_hyp : ¬ (p : ℤ) ∣ D := by
          intro hd
          have := Nat.le_of_dvd (Int.natAbs_pos.2 hD) (Int.ofNat_dvd_left.1 hd)
          omega
        exact core_arithmetic_le_of_prime_lem_38 f hk hpp (hR f u v D p k hpp (by omega) hUV h_nat_deg_hyp)
      have hsum : ∑ p ∈ T, (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 / 2 := by
        calc ∑ p ∈ T, (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k
            ≤ ∑ p ∈ T, (r : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum h_eq_hyp_4880
          _ ≤ ∑ i ∈ Ioo N (w + 1), (r : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
            obtain ⟨_, h1, h2⟩ := h_prime_mem_hyp_4 p hp
            exact mem_Ioo.2 ⟨h1, h2⟩
          _ = (r : ℝ) * ∑ i ∈ Ioo N (w + 1), ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
          _ ≤ (r : ℝ) * (2 / ((N : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le N (w + 1)) (Nat.cast_nonneg _)
          _ ≤ 1 / 2 := by
            have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
            have log_le_fld_16 : 4 * (r : ℝ) ≤ (N : ℝ) + 1 := by
              have : 4 * r ≤ N + 1 := by omega
              exact_mod_cast this
            rw [mul_div_assoc', div_le_div_iff₀ hN1 (by norm_num)]
            linarith
      have mvpoly_poly_tot_deg_le_lem_206 : 1 / 2 ≤ ∏ p ∈ T, polynomialRingsDef_372 f k p := by
        have := sum_prod_le_lem_46 T
          (fun p => (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k)
          (fun p hp => (core_arithmetic_le_of_prime_lem_40 f k (h_prime_mem_hyp_4 p hp).1).1)
          (fun p hp => (core_arithmetic_le_of_prime_lem_40 f k (h_prime_mem_hyp_4 p hp).1).2)
        unfold polynomialRingsDef_372
        linarith
      rw [hsplit]
      nlinarith
    exact lt_of_lt_of_le (half_pos hA) (le_ciInf hbound)

end Corollaries
