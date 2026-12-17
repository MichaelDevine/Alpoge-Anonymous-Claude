import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceFinrankLe98
import Proofs.NumberField.NumberFieldPlaceFinrank72
import Proofs.NumberField.NumberFieldPlaceFinrankEq45
import Proofs.NumberField.NumberFieldPlaceFinrankLe96
import Proofs.NumberField.NumberFieldPlaceIdeal11

namespace AuxNs288

namespace AuxNs3766

namespace aux_sym_28

open NumberField NumberField.InfinitePlace Filter Topology

open IsDedekindDomain aux_sym_193

private noncomputable def numberFieldIdealLogDef_2 {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma ideal_log_eq_lem_10 {K : Type*} [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n)
    (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + numberFieldIdealLogDef_2 n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold numberFieldIdealLogDef_2
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma ideal_log_eq_of_number_field_lem_2 {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    aux_sym_3132 K n = ∑ v ∈ (aux_sym_10192 (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold aux_sym_3132
  apply finsum_eq_sum_of_support_subset
  intro v aux_sym_6589
  rw [Function.mem_support] at aux_sym_6589
  obtain ⟨k, hk, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_6589
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at aux_sym_8036 with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · exact absurd rfl aux_sym_8036

private lemma ideal_card_eq_of_number_field_lem {K : Type*} [Field K] [NumberField K] (n : ℕ) (B : ℕ)
    (hB : n ≤ B) :
    numberFieldIdealDef_6 K n = (((aux_sym_10192 (K := K) B).toFinset.filter
      (fun v => Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold numberFieldIdealDef_6
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
  constructor
  · intro h
    exact ⟨h ▸ hB, h⟩
  · intro h
    exact h.2

private lemma log_sum_eq_of_number_field_lem_2 {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    aux_sym_3132 K n = numberFieldIdealDef_6 K n * Real.log n +
      ∑ v ∈ (aux_sym_10192 (K := K) n).toFinset, numberFieldIdealLogDef_2 n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold aux_sym_3132 numberFieldIdealLogDef_2
    simp
  rw [ideal_log_eq_of_number_field_lem_2, Finset.sum_congr rfl (fun v _ => ideal_log_eq_lem_10 n hn v),
    Finset.sum_add_distrib, ideal_card_eq_of_number_field_lem n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma log_eq_of_number_field_prime_lem {K : Type*} [Field K] [NumberField K] (p : ℕ)
    (hp : p.Prime) : aux_sym_3132 K p = numberFieldIdealDef_6 K p * Real.log p := by
  rw [log_sum_eq_of_number_field_lem_2 p]
  have : ∀ v : HeightOneSpectrum (𝓞 K), numberFieldIdealLogDef_2 p v = 0 := by
    intro v
    unfold numberFieldIdealLogDef_2
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h ▸ hp)
      omega
    · rfl
  simp [this]

private lemma log_le_lem_429 (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / Real.log n ≤ 1 := by
  rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  · exact (div_le_one h).mpr ArithmeticFunction.vonMangoldt_le_log

private lemma prime_log_lem :
    Summable (fun n : ℕ => if n.Prime then (0 : ℝ) else
      ArithmeticFunction.vonMangoldt n / Real.log n / n) := by
  set g : ℕ → ℝ := fun n => if n.Prime then (0 : ℝ) else
      ArithmeticFunction.vonMangoldt n / Real.log n / n with hg
  have g_nonneg : ∀ n, 0 ≤ g n := by
    intro n
    simp only [hg]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.log_natCast_nonneg n)) (Nat.cast_nonneg n)
  have aux_sym_1786 : ∀ n, g n ≤ 1 / (n : ℝ) := by
    intro n
    simp only [hg]
    split_ifs
    · exact one_div_nonneg.mpr (Nat.cast_nonneg n)
    · exact div_le_div_of_nonneg_right (log_le_lem_429 n) (Nat.cast_nonneg n)
  let φ : Nat.Primes × ℕ → ℕ := fun x => (x.1 : ℕ) ^ (x.2 + 2)
  have hinj : Function.Injective φ := by
    rintro ⟨p, j⟩ ⟨q, i⟩ h
    simp only [φ] at h
    have hpq : (p : ℕ) = q := by
      have h1 : (p : ℕ) ∣ (q : ℕ) ^ (i + 2) := h ▸ dvd_pow_self _ (by omega)
      exact (Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (p.prop.dvd_of_dvd_pow h1)
    rw [hpq] at h
    have hji : j + 2 = i + 2 := Nat.pow_right_injective q.prop.two_le h
    have hpq' : p = q := Nat.Primes.coe_nat_injective hpq
    rw [hpq', show j = i by omega]
  have hsupp : ∀ n ∉ Set.range φ, g n = 0 := by
    intro n hn
    simp only [hg]
    split_ifs with hp
    · rfl
    · by_contra aux_sym_8036
      have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
        intro h0
        apply aux_sym_8036
        rw [h0, zero_div, zero_div]
      rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
      obtain ⟨p, k, hp', hk, rfl⟩ := hΛ
      have aux_sym_6640 : k ≠ 1 := by
        rintro rfl
        exact hp (by simpa using hp')
      exact hn ⟨(⟨p, hp'⟩, k - 2), by simp only [φ]; congr 1; omega⟩
  rw [← hinj.summable_iff hsupp]
  have hk : Summable (fun x : Nat.Primes × ℕ => (((x.1 : ℕ) : ℝ) ^ 2)⁻¹ *
      (((x.1 : ℕ) : ℝ)⁻¹) ^ x.2) := by
    have hpos : ∀ p : Nat.Primes, (2 : ℝ) ≤ ((p : ℕ) : ℝ) := fun p => by
      exact_mod_cast p.prop.two_le
    have hr0 : ∀ p : Nat.Primes, 0 ≤ (((p : ℕ) : ℝ))⁻¹ := fun p => inv_nonneg.mpr (Nat.cast_nonneg _)
    have hr1 : ∀ p : Nat.Primes, (((p : ℕ) : ℝ))⁻¹ < 1 := fun p =>
      inv_lt_one_of_one_lt₀ (by linarith [hpos p])
    rw [summable_prod_of_nonneg (fun x => by
      exact mul_nonneg (inv_nonneg.mpr (by positivity)) (pow_nonneg (hr0 x.1) _))]
    refine ⟨fun p => ?_, ?_⟩
    · simp only
      exact (summable_geometric_of_lt_one (hr0 p) (hr1 p)).mul_left ((((p : ℕ) : ℝ) ^ 2)⁻¹)
    have h_step_16894 : Summable (fun p : Nat.Primes => 2 * ((((p : ℕ) : ℝ)) ^ 2)⁻¹) :=
      ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective
        Nat.Primes.coe_nat_injective).mul_left 2
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) h_step_16894
    · exact tsum_nonneg fun j =>
        mul_nonneg (inv_nonneg.mpr (by positivity)) (pow_nonneg (hr0 p) _)
    · simp only
      rw [tsum_mul_left, tsum_geometric_of_lt_one (hr0 p) (hr1 p), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by positivity))
      have h2 : (((p : ℕ) : ℝ))⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (hpos p)
      refine inv_le_of_inv_le₀ (by norm_num) ?_
      linarith
  refine Summable.of_nonneg_of_le (fun x => g_nonneg _) (fun x => ?_) hk
  refine (aux_sym_1786 _).trans (le_of_eq ?_)
  simp only [φ]
  push_cast
  rw [one_div, pow_add, mul_inv, inv_pow, mul_comm]

theorem log_eq_zero_of_number_field_lem (M : Type*) [Field M] [NumberField M] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s → 0 < (dedekindZeta M s).re ∧ (dedekindZeta M s).im = 0 ∧
      Real.log (dedekindZeta M s).re ≤
        (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))).primeIdealZetaSum s + C := by
  set D : ℝ := (Module.finrank ℚ M : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set g : ℕ → ℝ := fun n => if n.Prime then (0 : ℝ) else
      ArithmeticFunction.vonMangoldt n / Real.log n / n with hg
  have hgs : Summable g := prime_log_lem
  refine ⟨D * ∑' n, g n, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  set b : ℕ → ℝ := fun n => aux_sym_3132 M n / Real.log n / (n : ℝ) ^ s with hb
  have hE : LSeries (fun n ↦ (aux_sym_3132 M n : ℂ) / (Real.log n : ℂ)) (s : ℂ) =
      ((∑' n, b n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1
    ext n
    rw [LSeries.term]
    split_ifs with h
    · simp [hb, h]
    · simp only [hb, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n),
        Complex.ofReal_natCast]
  have hz : dedekindZeta M s = ((Real.exp (∑' n, b n) : ℝ) : ℂ) := by
    rw [aux_sym_193.complex_exp_eq_lem_7 (by simpa using hs), hE, Complex.ofReal_exp]
  rw [hz, Complex.ofReal_re, Complex.ofReal_im, Real.log_exp]
  refine ⟨Real.exp_pos _, rfl, ?_⟩
  have hc := ideal_eq_of_number_field_lem (K := M) Set.univ hs
  set c : ℕ → ℝ := fun n : ℕ => (({v ∈ (Set.univ : Set (HeightOneSpectrum (𝓞 M))) |
    Ideal.absNorm v.asIdeal = n}.ncard : ℝ) * (n : ℝ) ^ (-s)) with h_step_47321
  have hbs : Summable b := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      ((Real.summable_nat_rpow_inv.mpr hs).mul_left D)
    · exact div_nonneg (div_nonneg (aux_le_lem_4888 n) (Real.log_natCast_nonneg n))
        (Real.rpow_nonneg (Nat.cast_nonneg n) s)
    · simp only [hb]
      rw [div_eq_mul_inv _ ((n : ℝ) ^ s)]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s))
      rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
      · rw [← h, div_zero]
        exact hD0
      · rw [div_le_iff₀ h]
        calc aux_sym_3132 M n ≤ D * ArithmeticFunction.vonMangoldt n := finrank_le_lem_47 n
          _ ≤ D * Real.log n := mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hD0
  set e : ℕ → ℝ := fun n => b n - c n with he
  have aux_sym_2136 : Summable e := hbs.sub hc.summable
  have h_step_16019 : HasSum b ((Set.univ : Set (HeightOneSpectrum (𝓞 M))).primeIdealZetaSum s +
      ∑' n, e n) := by
    have := hc.add aux_sym_2136.hasSum
    convert this using 1
    ext n
    simp only [he]
    ring
  rw [h_step_16019.tsum_eq]
  suffices key : ∑' n, e n ≤ D * ∑' n, g n by linarith
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_) aux_sym_2136 (hgs.mul_left D)
  by_cases hp : n.Prime
  · have h0 : e n = 0 := by
      simp only [he, hb, h_step_47321]
      rw [log_eq_of_number_field_prime_lem n hp, Set.sep_univ]
      have hl : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      rw [mul_div_cancel_right₀ _ hl, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      unfold numberFieldIdealDef_6
      ring
    rw [h0]
    simp only [hg, hp, ↓reduceIte, mul_zero]
    exact le_rfl
  · have hc0 : 0 ≤ c n :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have h1 : b n ≤ D * g n := by
      simp only [hb, hg, hp, ↓reduceIte]
      have hx : aux_sym_3132 M n / Real.log n ≤
          D * (ArithmeticFunction.vonMangoldt n / Real.log n) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (finrank_le_lem_47 n) (Real.log_natCast_nonneg n)
      have hx0 : 0 ≤ aux_sym_3132 M n / Real.log n :=
        div_nonneg (aux_le_lem_4888 n) (Real.log_natCast_nonneg n)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hns : (n : ℝ) ≤ (n : ℝ) ^ s := by
          calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 hs.le
        calc aux_sym_3132 M n / Real.log   n / (n : ℝ) ^ s ≤ aux_sym_3132 M n / Real.log n / n :=
              div_le_div_of_nonneg_left hx0 (by linarith) hns
          _ ≤ D * (ArithmeticFunction.vonMangoldt n / Real.log n) / n :=
              div_le_div_of_nonneg_right hx (by linarith)
          _ = _ := by ring
    simp only [he]
    linarith

end aux_sym_28

end AuxNs3766

end AuxNs288

