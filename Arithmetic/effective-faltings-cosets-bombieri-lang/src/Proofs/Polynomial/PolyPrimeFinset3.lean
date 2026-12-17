module
public import Proofs.Polynomial.PolyPrimeComputable4

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset

private def polyDef_61 (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k

private def polyPrimeProdDef (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, polyDef_61 f k p

private theorem le_of_poly_lem_132 (f : ℤ[X]) (q : ℕ) : polyEvalDef_5 f q ≤ q := by
  unfold polyEvalDef_5
  exact (card_filter_le _ _).trans (card_range q).le

private theorem le_of_poly_prime_lem_2 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k ∧
      (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).2 ?_⟩
  have := le_of_poly_lem_132 f (p ^ k)
  exact_mod_cast this

private theorem le_of_poly_prime_lem_5 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ polyDef_61 f k p :=
  sub_nonneg.2 (le_of_poly_prime_lem_2 f k hp).2

private theorem le_of_poly_prime_lem_4 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    polyDef_61 f k p ≤ 1 :=
  sub_le_self _ (le_of_poly_prime_lem_2 f k hp).1

private theorem le_of_poly_prime_lem (f : ℤ[X]) {k p r : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hr : polyEvalDef_5 f (p ^ k) ≤ r) :
    (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ r * ((p : ℝ) ^ 2)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hpk : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hk
  rw [← div_eq_mul_inv]
  calc (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ (r : ℝ) / (p : ℝ) ^ k := by
        gcongr
    _ ≤ (r : ℝ) / (p : ℝ) ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp2 hpk

private theorem sum_prod_le_of_finset_lem_14 (s : Finset ℕ) (x : ℕ → ℝ)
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
  have aux_sym_4153 := h1 a (mem_insert_self a s)
  nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 aux_sym_4153), mul_nonneg ha0 hs0]

private theorem le_of_poly_lem_105 (f : ℤ[X]) (k z : ℕ) :
    0 ≤ polyPrimeProdDef f k z ∧ polyPrimeProdDef f k z ≤ 1 :=
  ⟨prod_nonneg fun _ hp => le_of_poly_prime_lem_5 f k (mem_filter.1 hp).2,
    prod_le_one₀ (fun _ hp => le_of_poly_prime_lem_5 f k (mem_filter.1 hp).2)
      fun _ hp => le_of_poly_prime_lem_4 f k (mem_filter.1 hp).2⟩

private theorem le_of_poly_lem_12 (f : ℤ[X]) (k : ℕ) {z w : ℕ} (h : z ≤ w) :
    polyPrimeProdDef f k w ≤ polyPrimeProdDef f k z := by
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ (range (w + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  unfold polyPrimeProdDef
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun _ hp => ?_) (prod_le_one₀ (fun _ hp => ?_)
    fun _ hp => ?_)
  · exact le_of_poly_prime_lem_5 f k (mem_filter.1 hp).2
  · exact le_of_poly_prime_lem_5 f k (mem_filter.1 (mem_sdiff.1 hp).1).2
  · exact le_of_poly_prime_lem_4 f k (mem_filter.1 (mem_sdiff.1 hp).1).2

private theorem sum_le_lem_4 (z : ℕ) (hz : 1 ≤ z) {w : ℕ} (hzw : z ≤ w) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ - (w : ℝ)⁻¹ := by
  induction w, hzw using Nat.le_induction with
  | base => simp
  | succ n h_step_45960 ih =>
    rw [sum_Ioc_succ_top h_step_45960]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hz.trans h_step_45960
    have aux_sym_5024 : ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (by positivity)
        (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private theorem sum_le_lem_172 (z : ℕ) (hz : 1 ≤ z) (w : ℕ) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ := by
  rcases le_total z w with hzw | hwz
  · have := sum_le_lem_4 z hz hzw
    have : (0 : ℝ) ≤ (w : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    linarith
  · rw [Ioc_eq_empty_of_le hwz, sum_empty]
    exact inv_nonneg.2 (Nat.cast_nonneg _)

theorem aux_lem_30721 : auxDef_6708 := by
  intro hB hR f hf H hH k hk z hz
  obtain ⟨u, v, D, hD0, h_step_19628, hUV⟩ := hB f hf H hH
  set d := f.natDegree
  have h_step_25083 : D.natAbs ≤ auxDef_3375 d H := by
    rw [Int.abs_eq_natAbs] at h_step_19628
    exact_mod_cast h_step_19628
  have hD1 : 1 ≤ D.natAbs := Int.natAbs_pos.2 hD0
  have aux_sym_10234 : 1 ≤ z := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast aux_sym_10234
  have h_step_24935 : (0 : ℝ) ≤ (d : ℝ) / z := div_nonneg (Nat.cast_nonneg _) hzpos.le
  change 0 ≤ polyPrimeProdDef f k z - ⨅ w : ℕ, polyPrimeProdDef f k w ∧
    polyPrimeProdDef f k z - ⨅ w : ℕ, polyPrimeProdDef f k w ≤ (d : ℝ) / z
  have hbdd : BddBelow (Set.range (polyPrimeProdDef f k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (le_of_poly_lem_105 f k w).1
  have aux_sym_8976 : ∀ w, polyPrimeProdDef f k z - (d : ℝ) / z ≤ polyPrimeProdDef f k w := by
    intro w
    rcases le_total w z with hwz | hzw
    · have := le_of_poly_lem_12 f k hwz
      linarith
    set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ z) with hT
    have hsplit : polyPrimeProdDef f k w =
        polyPrimeProdDef f k z * ∏ p ∈ T, polyDef_61 f k p := by
      unfold polyPrimeProdDef
      rw [← prod_filter_mul_prod_filter_not ((range (w + 1)).filter Nat.Prime)
        (fun p => p ≤ z)]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, hpz⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hpz, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
    have h_step_9136 : ∀ p ∈ T, p.Prime ∧ z < p ∧ p ≤ w := by
      intro p hp
      rw [hT, mem_filter, mem_filter, mem_range] at hp
      exact ⟨hp.1.2, by omega, by omega⟩
    have h_step_28292 : ∀ p ∈ T, (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        d * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      obtain ⟨hpp, hpz, _⟩ := h_step_9136 p hp
      have h_step_5827 : ¬ (p : ℤ) ∣ D := by
        intro hdvd
        have := Nat.le_of_dvd (Int.natAbs_pos.2 hD0) (Int.ofNat_dvd_left.1 hdvd)
        omega
      exact le_of_poly_prime_lem f hk hpp (hR f u v D p k hpp (by omega) hUV h_step_5827)
    have hsum : ∑ p ∈ T, (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        (d : ℝ) / z := by
      calc ∑ p ∈ T, (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k
          ≤ ∑ p ∈ T, (d : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum h_step_28292
        _ ≤ ∑ i ∈ Ioc z w, (d : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
          obtain ⟨_, h1, h2⟩ := h_step_9136 p hp
          exact mem_Ioc.2 ⟨h1, h2⟩
        _ = (d : ℝ) * ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ (d : ℝ) * (z : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_le_lem_172 z aux_sym_10234 w) (Nat.cast_nonneg _)
        _ = (d : ℝ) / z := (div_eq_mul_inv _ _).symm
    have aux_sym_8200 : 1 - (d : ℝ) / z ≤ ∏ p ∈ T, polyDef_61 f k p := by
      have := sum_prod_le_of_finset_lem_14 T
        (fun p => (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k)
        (fun p hp => (le_of_poly_prime_lem_2 f k (h_step_9136 p hp).1).1)
        (fun p hp => (le_of_poly_prime_lem_2 f k (h_step_9136 p hp).1).2)
      unfold polyDef_61
      linarith
    obtain ⟨hP0, hP1⟩ := le_of_poly_lem_105 f k z
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left aux_sym_8200 hP0
    have h2 : polyPrimeProdDef f k z * ((d : ℝ) / z) ≤ (d : ℝ) / z :=
      mul_le_of_le_one_left h_step_24935 hP1
    nlinarith
  refine ⟨sub_nonneg.2 (ciInf_le hbdd z), ?_⟩
  have := le_ciInf aux_sym_8976
  linarith

end AuxNs3019.AuxNs5030
