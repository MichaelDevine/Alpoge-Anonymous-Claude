module
public import Proofs.Polynomial.PolyPrimeCoeff

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial Filter Topology

private def polyDef_185 (f : ℤ[X]) (k d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * aux_sym_6625 f (d ^ k) / (d : ℝ) ^ k

private lemma le_of_poly_lem_4 (f : ℤ[X]) (n : ℕ) : aux_sym_6625 f n ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

private lemma eq_of_poly_lem_52 (f : ℤ[X]) (n : ℕ) : AuxNs3019.AuxNs2755.polyFinsetCardDef_14 f n = aux_sym_6625 f n := rfl

private lemma eq_zero_of_poly_lem_40 (f : ℤ[X]) (k : ℕ) : polyDef_185 f k 0 = 0 := by
  simp [polyDef_185]

private lemma eq_of_poly_lem_226 (f : ℤ[X]) (k : ℕ) : polyDef_185 f k 1 = 1 := by
  simp [polyDef_185, aux_sym_6625]

private lemma eq_of_poly_coprime_lem (hM : AuxNs1475) (f : ℤ[X]) (k : ℕ) {m n : ℕ} (h : m.Coprime n) :
    polyDef_185 f k (m * n) = polyDef_185 f k m * polyDef_185 f k n := by
  have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
  have hρ : aux_sym_6625 f ((m * n) ^ k) = aux_sym_6625 f (m ^ k) * aux_sym_6625 f (n ^ k) := by
    rw [mul_pow]; exact hM f _ _ (Nat.Coprime.pow k k h)
  rw [polyDef_185, polyDef_185, polyDef_185, hμ, hρ]
  push_cast
  ring

private lemma sum_eq_of_poly_prime_lem (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, polyDef_185 f k (p ^ e) = 1 - (aux_sym_6625 f (p ^ k) : ℝ) / (p : ℝ) ^ k := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, polyDef_185, aux_sym_6625, ArithmeticFunction.moebius_apply_prime hp]
    ring
  · intro e he
    have aux_sym_5187 : 2 ≤ e := by simp at he; omega
    have he1 : e ≠ 1 := by omega
    rw [polyDef_185, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp [he1]

private lemma ne_zero_of_poly_lem_2 {f : ℤ[X]} (hf : (f.map (Int.castRingHom ℚ)).Separable) : f ≠ 0 := by
  rintro rfl
  exact Polynomial.not_separable_zero (by simpa using hf)

private lemma eq_zero_of_poly_coeff_lem (f : ℤ[X]) {k : ℕ} (hk : k ≠ 0) (hf : f ≠ 0) (h0 : f.natDegree = 0) {d : ℕ}
    (hd : (f.coeff 0).natAbs < d) : polyDef_185 f k d = 0 := by
  have aux_sym_398 : ∀ x : ℤ, f.eval x = f.coeff 0 := fun x => by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
    simp
  have hc : f.coeff 0 ≠ 0 := by
    intro hc
    exact hf (by rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero])
  have hρ : aux_sym_6625 f (d ^ k) = 0 := by
    simp only [aux_sym_6625, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    rw [aux_sym_398, Int.natCast_dvd] at hx
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hx
    have h2 := Nat.le_self_pow hk d
    omega
  simp [polyDef_185, hρ]

private lemma norm_le_of_poly_lem (hR : AuxNs3562) (hO : AuxNs928) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) (aux_sym_8921 : 1 ≤ f.natDegree) {k : ℕ} (hk : 2 ≤ k) :
    ∃ K : ℝ, ∀ d : ℕ, ‖polyDef_185 f k d‖ ≤ K * (d : ℝ) ^ ((1 / 2 : ℝ) - 2) := by
  obtain ⟨C, hC⟩ := hR f k hf aux_sym_8921 (by omega)
  obtain ⟨C', hC'⟩ := hO f.natDegree (1 / 2) (by norm_num)
  have h_step_17917 : 1 ≤ C' := by simpa using hC' 1 le_rfl
  have h_step_54855 : 0 ≤ C' := by linarith
  refine ⟨C * C', fun d => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [eq_zero_of_poly_lem_40, norm_zero]
    positivity
  by_cases hsq : Squarefree d
  · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hρ : (aux_sym_6625 f (d ^ k)  : ℝ) ≤ C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by
      calc (aux_sym_6625 f (d ^ k) :   ℝ) ≤ C * (f.natDegree : ℝ) ^ d.primeFactors.card := by
            exact_mod_cast hC d hsq
        _ ≤ C * (C' * (d : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hC' d hd) (Nat.cast_nonneg _)
        _ = C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by ring
    have aux_sym_5406 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hd) hk
    have hsplit : (d : ℝ) ^ ((1 / 2 : ℝ) - 2) = (d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Real.rpow_sub hd', Real.rpow_two]
    rw [hsplit, Real.norm_eq_abs, polyDef_185, abs_div, abs_mul, Nat.abs_cast, abs_pow, Nat.abs_cast]
    calc |(ArithmeticFunction.moebius d : ℝ)| * aux_sym_6625 f (d ^ k) / (d : ℝ) ^ k
        ≤ 1 * (C * C' * (d : ℝ) ^ (1 / 2 : ℝ)) / (d : ℝ) ^ k := by
          gcongr
      _ ≤ C * C' * ((d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2) := by
          rw [one_mul, mul_div_assoc]
          gcongr
  · have hμ : ArithmeticFunction.moebius d = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    simp only [polyDef_185, hμ, Int.cast_zero, zero_mul, zero_div, norm_zero]
    positivity

private lemma norm_of_poly_lem_2 (hR : AuxNs3562) (hO : AuxNs928) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun d => ‖polyDef_185 f k d‖) := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | aux_sym_8921
  · refine summable_of_ne_finset_zero (s := Finset.range ((f.coeff 0).natAbs + 1)) fun d hd => ?_
    rw [eq_zero_of_poly_coeff_lem f (by omega) (ne_zero_of_poly_lem_2 hf) h0 (by simp at hd; omega), norm_zero]
  · obtain ⟨K, hK⟩ := norm_le_of_poly_lem hR hO hf aux_sym_8921 hk
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hK
      ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left K)

private lemma sum_prod_eq_of_poly_lem (f : ℤ[X]) (k z : ℕ) :
    AuxNs3019.AuxNs2755.polyPrimeFinsetDef_10 f k z = ∏ p ∈ Nat.primesBelow (z + 1), ∑' e : ℕ, polyDef_185 f k (p ^ e) := by
  unfold AuxNs3019.AuxNs2755.polyPrimeFinsetDef_10 Nat.primesBelow
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [sum_eq_of_poly_prime_lem f k (Finset.mem_filter.mp hp).2, AuxNs3019.AuxNs2755.polyDef_61, eq_of_poly_lem_52]

private lemma le_of_poly_lem_37 (f : ℤ[X]) (k p : ℕ) :
    0 ≤ AuxNs3019.AuxNs2755.polyDef_61 f k p ∧ AuxNs3019.AuxNs2755.polyDef_61 f k p ≤ 1 := by
  rw [AuxNs3019.AuxNs2755.polyDef_61, eq_of_poly_lem_52]
  have h : (aux_sym_6625 f (p ^ k) : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast le_of_poly_lem_4 f (p ^ k)
  constructor
  · rw [sub_nonneg]; exact div_le_one_of_le₀ h (by positivity)
  · have : 0 ≤ (aux_sym_6625 f (p ^ k) : ℝ) / (p : ℝ) ^ k := by positivity
    linarith

private lemma of_poly_lem_212 (f : ℤ[X]) (k : ℕ) : Antitone (AuxNs3019.AuxNs2755.polyPrimeFinsetDef_10 f k) := by
  intro y z hyz
  unfold AuxNs3019.AuxNs2755.polyPrimeFinsetDef_10
  have hsub : (Finset.range (y + 1)).filter Nat.Prime ⊆ (Finset.range (z + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega))
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun p _ => (le_of_poly_lem_37 f k p).1)
    (Finset.prod_le_one₀ (fun p _ => (le_of_poly_lem_37 f k p).1) fun p _ => (le_of_poly_lem_37 f k p).2)

theorem aux_lem_14861 (hM : AuxNs1475) (hR : AuxNs3562) (hO : AuxNs928) : polyDef_113 := by
  intro f hf k hk
  have hfd : polySumDef_29 f k = ∑' d : ℕ, polyDef_185 f k d := rfl
  have hlim : Tendsto (AuxNs3019.AuxNs2755.polyPrimeFinsetDef_10 f k) atTop (𝓝 (polySumDef_29 f k)) := by
    rw [hfd]
    have h := (EulerProduct.eulerProduct (eq_of_poly_lem_226 f k) (fun h => eq_of_poly_coprime_lem hM f k h)
      (norm_of_poly_lem_2 hR hO hf hk) (eq_zero_of_poly_lem_40 f k)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, ← sum_prod_eq_of_poly_lem] using h
  have hinf := tendsto_atTop_ciInf (of_poly_lem_212 f k)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact Finset.prod_nonneg fun p _ => (le_of_poly_lem_37 f k p).1⟩
  exact tendsto_nhds_unique hlim hinf

end aux_sym_5167.AuxNs6011
