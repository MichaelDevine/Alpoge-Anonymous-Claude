module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceExistsPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial Filter Topology

private def IsLinearRecurrenceLePred26 (f : ℤ[X]) (k d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * abelianHeightsDef_528 f (d ^ k) / (d : ℝ) ^ k

private lemma card_le_lem_36 (f : ℤ[X]) (n : ℕ) : abelianHeightsDef_528 f n ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

private lemma linear_recurrence_eq_zero_lem_20 (f : ℤ[X]) (n : ℕ) : Corollaries.PolynomialRingsNs910.cardDef_90 f n = abelianHeightsDef_528 f n := rfl

private lemma linear_recurrence_eq_zero_lem_88 (f : ℤ[X]) (k : ℕ) : IsLinearRecurrenceLePred26 f k 0 = 0 := by
  simp [IsLinearRecurrenceLePred26]

private lemma coprime_eq_lem_46 (f : ℤ[X]) (k : ℕ) : IsLinearRecurrenceLePred26 f k 1 = 1 := by
  simp [IsLinearRecurrenceLePred26, abelianHeightsDef_528]

private lemma linear_recurrence_eq_of_coprime_lem (hM : CombinatoricsGraphNs198) (f : ℤ[X]) (k : ℕ) {m n : ℕ} (h : m.Coprime n) :
    IsLinearRecurrenceLePred26 f k (m * n) = IsLinearRecurrenceLePred26 f k m * IsLinearRecurrenceLePred26 f k n := by
  have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
  have hρ : abelianHeightsDef_528 f ((m * n) ^ k) = abelianHeightsDef_528 f (m ^ k) * abelianHeightsDef_528 f (n ^ k) := by
    rw [mul_pow]; exact hM f _ _ (Nat.Coprime.pow k k h)
  rw [IsLinearRecurrenceLePred26, IsLinearRecurrenceLePred26, IsLinearRecurrenceLePred26, hμ, hρ]
  push_cast
  ring

private lemma linear_recurrence_eq_of_prime_sum_lem (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, IsLinearRecurrenceLePred26 f k (p ^ e) = 1 - (abelianHeightsDef_528 f (p ^ k) : ℝ) / (p : ℝ) ^ k := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, IsLinearRecurrenceLePred26, abelianHeightsDef_528, ArithmeticFunction.moebius_apply_prime hp]
    ring
  · intro e he
    have matrix_linear_eq_lem_6442 : 2 ≤ e := by simp at he; omega
    have he1 : e ≠ 1 := by omega
    rw [IsLinearRecurrenceLePred26, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp [he1]

private lemma poly_coeff_ne_zero_of_separable_lem {f : ℤ[X]} (hf : (f.map (Int.castRingHom ℚ)).Separable) : f ≠ 0 := by
  rintro rfl
  exact Polynomial.not_separable_zero (by simpa using hf)

private lemma linear_recurrence_eq_zero_of_coeff_nat_deg_lem (f : ℤ[X]) {k : ℕ} (hk : k ≠ 0) (hf : f ≠ 0) (h0 : f.natDegree = 0) {d : ℕ}
    (hd : (f.coeff 0).natAbs < d) : IsLinearRecurrenceLePred26 f k d = 0 := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ x : ℤ, f.eval x = f.coeff 0 := fun x => by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
    simp
  have hc : f.coeff 0 ≠ 0 := by
    intro hc
    exact hf (by rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero])
  have hρ : abelianHeightsDef_528 f (d ^ k) = 0 := by
    simp only [abelianHeightsDef_528, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, Int.natCast_dvd] at hx
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hx
    have h2 := Nat.le_self_pow hk d
    omega
  simp [IsLinearRecurrenceLePred26, hρ]

private lemma norm_le_of_separable_nat_deg_lem (hR : CombinatoricsGraphNs542) (hO : CombinatoricsGraphNs100) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) (IsPolyCoeffNatDegLePred6 : 1 ≤ f.natDegree) {k : ℕ} (hk : 2 ≤ k) :
    ∃ K : ℝ, ∀ d : ℕ, ‖IsLinearRecurrenceLePred26 f k d‖ ≤ K * (d : ℝ) ^ ((1 / 2 : ℝ) - 2) := by
  obtain ⟨C, hC⟩ := hR f k hf IsPolyCoeffNatDegLePred6 (by omega)
  obtain ⟨C', hC'⟩ := hO f.natDegree (1 / 2) (by norm_num)
  have h_le_hyp_4982 : 1 ≤ C' := by simpa using hC' 1 le_rfl
  have h_le_hyp_15100 : 0 ≤ C' := by linarith
  refine ⟨C * C', fun d => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [linear_recurrence_eq_zero_lem_88, norm_zero]
    positivity
  by_cases hsq : Squarefree d
  · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hρ : (abelianHeightsDef_528 f (d ^ k)  : ℝ) ≤ C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by
      calc (abelianHeightsDef_528 f (d ^ k) :   ℝ) ≤ C * (f.natDegree : ℝ) ^ d.primeFactors.card := by
            exact_mod_cast hC d hsq
        _ ≤ C * (C' * (d : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hC' d hd) (Nat.cast_nonneg _)
        _ = C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by ring
    have deriv_coeff_nat_deg_le_lem_6 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hd) hk
    have hsplit : (d : ℝ) ^ ((1 / 2 : ℝ) - 2) = (d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Real.rpow_sub hd', Real.rpow_two]
    rw [hsplit, Real.norm_eq_abs, IsLinearRecurrenceLePred26, abs_div, abs_mul, Nat.abs_cast, abs_pow, Nat.abs_cast]
    calc |(ArithmeticFunction.moebius d : ℝ)| * abelianHeightsDef_528 f (d ^ k) / (d : ℝ) ^ k
        ≤ 1 * (C * C' * (d : ℝ) ^ (1 / 2 : ℝ)) / (d : ℝ) ^ k := by
          gcongr
      _ ≤ C * C' * ((d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2) := by
          rw [one_mul, mul_div_assoc]
          gcongr
  · have hμ : ArithmeticFunction.moebius d = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    simp only [IsLinearRecurrenceLePred26, hμ, Int.cast_zero, zero_mul, zero_div, norm_zero]
    positivity

private lemma norm_eq_of_separable_lem (hR : CombinatoricsGraphNs542) (hO : CombinatoricsGraphNs100) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun d => ‖IsLinearRecurrenceLePred26 f k d‖) := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | IsPolyCoeffNatDegLePred6
  · refine summable_of_ne_finset_zero (s := Finset.range ((f.coeff 0).natAbs + 1)) fun d hd => ?_
    rw [linear_recurrence_eq_zero_of_coeff_nat_deg_lem f (by omega) (poly_coeff_ne_zero_of_separable_lem hf) h0 (by simp at hd; omega), norm_zero]
  · obtain ⟨K, hK⟩ := norm_le_of_separable_nat_deg_lem hR hO hf IsPolyCoeffNatDegLePred6 hk
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hK
      ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left K)

private lemma linear_recurrence_prop_of_sum_prod_lem (f : ℤ[X]) (k z : ℕ) :
    Corollaries.PolynomialRingsNs910.primeProdDef_8 f k z = ∏ p ∈ Nat.primesBelow (z + 1), ∑' e : ℕ, IsLinearRecurrenceLePred26 f k (p ^ e) := by
  unfold Corollaries.PolynomialRingsNs910.primeProdDef_8 Nat.primesBelow
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [linear_recurrence_eq_of_prime_sum_lem f k (Finset.mem_filter.mp hp).2, Corollaries.PolynomialRingsNs910.polynomialRingsDef_372, linear_recurrence_eq_zero_lem_20]

private lemma linear_recurrence_le_lem_34 (f : ℤ[X]) (k p : ℕ) :
    0 ≤ Corollaries.PolynomialRingsNs910.polynomialRingsDef_372 f k p ∧ Corollaries.PolynomialRingsNs910.polynomialRingsDef_372 f k p ≤ 1 := by
  rw [Corollaries.PolynomialRingsNs910.polynomialRingsDef_372, linear_recurrence_eq_zero_lem_20]
  have h : (abelianHeightsDef_528 f (p ^ k) : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast card_le_lem_36 f (p ^ k)
  constructor
  · rw [sub_nonneg]; exact div_le_one_of_le₀ h (by positivity)
  · have : 0 ≤ (abelianHeightsDef_528 f (p ^ k) : ℝ) / (p : ℝ) ^ k := by positivity
    linarith

private lemma prime_subset_lem_4 (f : ℤ[X]) (k : ℕ) : Antitone (Corollaries.PolynomialRingsNs910.primeProdDef_8 f k) := by
  intro y z hyz
  unfold Corollaries.PolynomialRingsNs910.primeProdDef_8
  have hsub : (Finset.range (y + 1)).filter Nat.Prime ⊆ (Finset.range (z + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega))
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun p _ => (linear_recurrence_le_lem_34 f k p).1)
    (Finset.prod_le_one₀ (fun p _ => (linear_recurrence_le_lem_34 f k p).1) fun p _ => (linear_recurrence_le_lem_34 f k p).2)

theorem sum_eq_lem_1154 (hM : CombinatoricsGraphNs198) (hR : CombinatoricsGraphNs542) (hO : CombinatoricsGraphNs100) : IsSeparableLePred4 := by
  intro f hf k hk
  have hfd : sumDef_456 f k = ∑' d : ℕ, IsLinearRecurrenceLePred26 f k d := rfl
  have hlim : Tendsto (Corollaries.PolynomialRingsNs910.primeProdDef_8 f k) atTop (𝓝 (sumDef_456 f k)) := by
    rw [hfd]
    have h := (EulerProduct.eulerProduct (coprime_eq_lem_46 f k) (fun h => linear_recurrence_eq_of_coprime_lem hM f k h)
      (norm_eq_of_separable_lem hR hO hf hk) (linear_recurrence_eq_zero_lem_88 f k)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, ← linear_recurrence_prop_of_sum_prod_lem] using h
  have hinf := tendsto_atTop_ciInf (prime_subset_lem_4 f k)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact Finset.prod_nonneg fun p _ => (linear_recurrence_le_lem_34 f k p).1⟩
  exact tendsto_nhds_unique hlim hinf

end Arithmetic2.LinearRecurrenceNs154
