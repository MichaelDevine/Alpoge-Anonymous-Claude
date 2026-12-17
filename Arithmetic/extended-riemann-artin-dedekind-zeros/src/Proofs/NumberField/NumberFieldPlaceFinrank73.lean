import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceIdeal11
import Proofs.NumberField.NumberFieldPlaceIdealLe21
import Proofs.NumberField.NumberFieldPlaceFinrankLt11
import Proofs.NumberField.NumberFieldPlaceFinrankLe96
import Proofs.NumberField.NumberFieldPlaceFinrank72
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceFinrankLe98
import Proofs.NumberField.NumberFieldPlaceFinrankEq45

namespace AuxNs288

namespace AuxNs3766

namespace NumberFieldPlaceNs29

open NumberField NumberField.InfinitePlace Filter Topology

open IsDedekindDomain aux_sym_193

private noncomputable def numberFieldIdealLogDef_2 {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma le_of_number_field_lem_66 {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ numberFieldIdealLogDef_2 n v := by
  unfold numberFieldIdealLogDef_2
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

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

private lemma log_le_of_number_field_lem_20 {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    numberFieldIdealDef_6 K n * Real.log n ≤ aux_sym_3132 K n := by
  rw [log_sum_eq_of_number_field_lem_2 n]
  have := Finset.sum_nonneg (fun v (_ : v ∈ (aux_sym_10192 (K := K) n).toFinset) =>
    le_of_number_field_lem_66 n v)
  linarith

theorem log_le_of_number_field_lem_32 (M : Type*) [Field M] [NumberField M] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s →
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))).primeIdealZetaSum s ≤
        Real.log (dedekindZeta M s).re + C := by
  set C : ℝ := (({v : HeightOneSpectrum (𝓞 M) | Ideal.absNorm v.asIdeal = 1}.ncard : ℕ) : ℝ)
    with hC
  refine ⟨C, fun s hs => ?_⟩
  set D : ℝ := (Module.finrank ℚ M : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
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
  rw [hz, Complex.ofReal_re, Real.log_exp]
  have aux_sym_989 : ∀ n, 0 ≤ b n := fun n =>
    div_nonneg (div_nonneg (aux_le_lem_4888 n) (Real.log_natCast_nonneg n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) s)
  have hbs : Summable b := by
    refine Summable.of_nonneg_of_le aux_sym_989 (fun n => ?_)
      ((Real.summable_nat_rpow_inv.mpr hs).mul_left D)
    simp only [hb]
    rw [div_eq_mul_inv _ ((n : ℝ) ^ s)]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
    · rw [← h, div_zero]
      exact hD0
    · rw [div_le_iff₀ h]
      calc aux_sym_3132 M n ≤ D * ArithmeticFunction.vonMangoldt n := finrank_le_lem_47 n
        _ ≤ D * Real.log n := mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hD0
  have hc := aux_sym_28.ideal_eq_of_number_field_lem (K := M) Set.univ hs
  have hg : HasSum (fun n : ℕ => b n + (if n = 1 then C else 0)) ((∑' n, b n) + C) :=
    hbs.hasSum.add (hasSum_ite_eq 1 C)
  refine hasSum_le (fun n => ?_) hc hg
  rw [Set.sep_univ]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have h0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
        rw [Nat.cast_zero]
        exact Real.zero_rpow (by linarith)
      rw [h0, mul_zero]
      have := aux_sym_989 0
      simp only [show (0 : ℕ) ≠ 1 from by decide, ↓reduceIte, add_zero]
      exact this
    · have := aux_sym_989 1
      simp only [↓reduceIte, Nat.cast_one, Real.one_rpow, mul_one, hC]
      linarith
  · have hn1 : n ≠ 1 := by omega
    simp only [hn1, ↓reduceIte, add_zero, hb]
    have aux_sym_5417 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have h_step_2030 := log_le_of_number_field_lem_20 (K := M) n
    unfold numberFieldIdealDef_6 at h_step_2030
    have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hns.le
    rw [le_div_iff₀ aux_sym_5417]
    exact h_step_2030

end NumberFieldPlaceNs29

end AuxNs3766

end AuxNs288
