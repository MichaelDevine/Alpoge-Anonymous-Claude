import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceFinrankLe98
import Proofs.NumberField.NumberFieldPlaceFinrankEq45

namespace AuxNs288

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace aux_sym_193

noncomputable def numberFieldIdealDef_6 (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ({v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n}.ncard : ℝ)

variable {K : Type} [Field K] [NumberField K]

private lemma aux_sym_4864 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := ideal_prime_lt_lem v
  rw [h]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private noncomputable def idealLogFinsetDef (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma aux_le_lem_5626 (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ idealLogFinsetDef n v := by
  unfold idealLogFinsetDef
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

private lemma ideal_log_eq_lem (n : ℕ) (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + idealLogFinsetDef n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold idealLogFinsetDef
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma ideal_log_eq_lem_7 (n : ℕ) :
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

private lemma ideal_card_eq_lem_6 (n : ℕ) (B : ℕ) (hB : n ≤ B) :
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

private lemma log_sum_eq_lem_34 (n : ℕ) :
    aux_sym_3132 K n = numberFieldIdealDef_6 K n * Real.log n +
      ∑ v ∈ (aux_sym_10192 (K := K) n).toFinset, idealLogFinsetDef n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold aux_sym_3132 idealLogFinsetDef
    simp
  rw [ideal_log_eq_lem_7, Finset.sum_congr rfl (fun v _ => ideal_log_eq_lem n hn v),
    Finset.sum_add_distrib, ideal_card_eq_lem_6 n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem aux_eq_zero_lem_750 : numberFieldIdealDef_6 K 0 = 0 ∧ numberFieldIdealDef_6 K 1 = 0 := by
  have key : ∀ n : ℕ, n < 2 → numberFieldIdealDef_6 K n = 0 := by
    intro n hn
    unfold numberFieldIdealDef_6
    have : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := aux_sym_4864 v
      omega
    rw [this, Set.ncard_empty, Nat.cast_zero]
  exact ⟨key 0 (by norm_num), key 1 (by norm_num)⟩

theorem finrank_log_le_lem_5 (n : ℕ) :
    0 ≤ aux_sym_3132 K n - numberFieldIdealDef_6 K n * Real.log n ∧
      aux_sym_3132 K n - numberFieldIdealDef_6 K n * Real.log n ≤
        Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  constructor
  · rw [log_sum_eq_lem_34 n, add_sub_cancel_left]
    exact Finset.sum_nonneg fun v _ => aux_le_lem_5626 n v
  · have h1 : 0 ≤ numberFieldIdealDef_6 K n * Real.log n :=
      mul_nonneg (by unfold numberFieldIdealDef_6; positivity) (Real.log_natCast_nonneg n)
    linarith [finrank_le_lem_47 (K := K) n]

theorem log_eq_of_prime_lem_4 (p : ℕ) (hp : p.Prime) :
    aux_sym_3132 K p = numberFieldIdealDef_6 K p * Real.log p := by
  rw [log_sum_eq_lem_34 p]
  have : ∀ v : HeightOneSpectrum (𝓞 K), idealLogFinsetDef p v = 0 := by
    intro v
    unfold idealLogFinsetDef
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h ▸ hp)
      omega
    · rfl
  simp [this]

theorem finset_sum_eq_lem_23 (x : ℝ) (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, numberFieldIdealDef_6 K n = (numberFieldIdealDef (K := K) Set.univ x : ℝ) := by
  classical
  set S := (aux_sym_10192 (K := K) ⌊x⌋₊).toFinset with hS
  have hc : numberFieldIdealDef (K := K) Set.univ x = S.card := by
    unfold numberFieldIdealDef
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, hS, Set.Finite.coe_toFinset]
    exact (Nat.le_floor_iff hx).symm
  rw [hc, Finset.card_eq_sum_card_fiberwise (f := fun v => Ideal.absNorm v.asIdeal)
    (t := Finset.Iic ⌊x⌋₊), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [ideal_card_eq_lem_6 n ⌊x⌋₊ (Finset.mem_Iic.mp hn)]
  · intro v aux_sym_6589
    have hv' : v ∈ S := Finset.mem_coe.mp aux_sym_6589
    rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv'
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hv')

end aux_sym_193

end AuxNs288
