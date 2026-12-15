module
public import Proofs.ArtinGalois.ArtinGaloisNs2296MvpolyPolyAbs

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset Real NumberField IsDedekindDomain Module AbcStatement Height

private lemma coeff_abs_prod_le_lem_2 (J k : ℕ) :
    |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| ≤ (J.factorial : ℤ) := by
  induction J generalizing k with
  | zero =>
    simp only [range_zero, prod_empty, Nat.factorial_zero, Nat.cast_one, coeff_one]
    split_ifs <;> simp
  | succ J ih =>
    rw [prod_range_succ, Nat.factorial_succ]
    push_cast
    cases k with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, abs_mul, abs_neg]
      have h1 := ih 0
      have h2 : |((J : ℤ))| = J := abs_of_nonneg (Nat.cast_nonneg J)
      rw [h2]
      nlinarith [abs_nonneg ((∏ i ∈ range J, (X - C (i : ℤ))).coeff 0),
        (Nat.cast_nonneg (J.factorial) : (0 : ℤ) ≤ J.factorial)]
    | succ k =>
      rw [coeff_mul_X_sub_C]
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : |((J : ℤ))| = J := abs_of_nonneg (Nat.cast_nonneg J)
      calc |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k -
            (∏ i ∈ range J, (X - C (i : ℤ))).coeff (k + 1) * (J : ℤ)|
          ≤ |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| +
            |(∏ i ∈ range J, (X - C (i : ℤ))).coeff (k + 1) * (J : ℤ)| := abs_sub _ _
        _ ≤ (J.factorial : ℤ) + (J.factorial : ℤ) * J := by
          rw [abs_mul, h3]
          exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg J))
        _ = ((J : ℤ) + 1) * J.factorial := by ring

private lemma coeff_abs_prod_le_lem_4 (J k : ℕ) :
    |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| ≤ ((J ^ J : ℕ) : ℤ) :=
  (coeff_abs_prod_le_lem_2 J k).trans (by exact_mod_cast Nat.factorial_le_pow J)

variable {K : Type} [Field K] [NumberField K]

private def valDef_12 (y : K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if v.valuation K y < 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0

private def IsPrimeSpectrumIdealNormIdealLtPred (x : K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if 1 < v.valuation K x then log (Ideal.absNorm v.asIdeal : ℝ) else 0

private lemma ideal_norm_ideal_lt_of_fin_place_lem_2 (v : HeightOneSpectrum (𝓞 K)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma prime_spectrum_le_lem_8 (y : K) (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ valDef_12 y v := by
  unfold valDef_12
  split_ifs
  exacts [(ideal_norm_ideal_lt_of_fin_place_lem_2 v).le, le_rfl]

private lemma witt_subspace_ne_zero_of_prime_spectrum_lem (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ IsPrimeSpectrumIdealNormIdealLtPred x v := by
  unfold IsPrimeSpectrumIdealNormIdealLtPred
  split_ifs
  exacts [(ideal_norm_ideal_lt_of_fin_place_lem_2 v).le, le_rfl]

private lemma abelian_heights_eq_lem_1498 {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma fin_place_ideal_norm_le_of_prime_spectrum_val_lem_10 (v : HeightOneSpectrum (𝓞 K)) (y : K) (k : ℕ)
    (h : WithZero.exp (k : ℤ) ≤ v.valuation K y) :
    k * log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y) := by
  have hN := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hmono := (WithZeroMulInt.toNNReal_strictMono hN).monotone h
  rw [abelian_heights_eq_lem_1498, zpow_natCast] at hmono
  have zmodDef_48 : (Ideal.absNorm v.asIdeal : ℝ) ^ k ≤ FinitePlace.mk v y := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    exact_mod_cast hmono
  have hN1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ k := pow_pos (zero_lt_one.trans hN1) k
  calc (k : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)
      = log ((Ideal.absNorm v.asIdeal : ℝ) ^ k) := (Real.log_pow _ k).symm
    _ ≤ log (FinitePlace.mk v y) := Real.log_le_log hpos zmodDef_48
    _ ≤ Real.posLog (FinitePlace.mk v y) := le_max_right _ _

private lemma fin_place_ideal_norm_le_of_prime_spectrum_val_lem_18 (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (k : ℕ) (h : v.valuation K y ≤ WithZero.exp (-(k : ℤ))) :
    k * log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  apply fin_place_ideal_norm_le_of_prime_spectrum_val_lem_10
  have h0 : v.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp] at h
  rw [map_inv₀, ← WithZero.exp_log h0, ← WithZero.exp_neg, WithZero.exp_le_exp]
  omega

private lemma fin_place_ideal_norm_le_of_prime_spectrum_val_lem_14 (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (h : v.valuation K y < 1) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  have h0 : v.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have key := fin_place_ideal_norm_le_of_prime_spectrum_val_lem_18 v hy 1 (by
    rw [← WithZero.exp_log h0, WithZero.exp_lt_one_iff] at h
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    omega)
  simpa using key

private lemma ideal_norm_ideal_le_of_fin_place_lem_38 (v : HeightOneSpectrum (𝓞 K)) {x : K}
    (h : 1 < v.valuation K x) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v x) := by
  have h0 : v.valuation K x ≠ 0 := ne_of_gt (zero_lt_one.trans h)
  have key := fin_place_ideal_norm_le_of_prime_spectrum_val_lem_10 v x 1 (by
    rw [← WithZero.exp_log h0, WithZero.one_lt_exp_iff] at h
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    omega)
  simpa using key

private lemma prime_spectrum_fin_place_supp_finite_lem (y : K) :
    (Function.support fun v : HeightOneSpectrum (𝓞 K) ↦
      Real.posLog (FinitePlace.mk v y)).Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [hy]
  have h : (Function.mulSupport fun w : FinitePlace K ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 K) ↦ FinitePlace.mk v :=
    FinitePlace.equivHeightOneSpectrum.symm.injective
  refine (h.preimage fun a _ b _ hab ↦ hinj hab).subset fun v core_arithmetic_eq_lem_15176 ↦ ?_
  simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at core_arithmetic_eq_lem_15176 ⊢
  intro h1
  exact core_arithmetic_eq_lem_15176 (by rw [h1, Real.posLog_one])

private lemma fin_place_log_height_le_of_sum_lem_4 (y : K) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y) =
      ∑ᶠ w : FinitePlace K, Real.posLog (w y) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ Real.posLog (w y))
  have h2 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v y) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  rw [h1]
  linarith

private lemma fin_place_le_of_prime_spectrum_lem_4 {y : K} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    valDef_12 y v ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  unfold valDef_12
  split_ifs with h
  · exact fin_place_ideal_norm_le_of_prime_spectrum_val_lem_14 v hy h
  · exact Real.posLog_nonneg

private lemma fin_place_le_of_prime_spectrum_lem_2 (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    IsPrimeSpectrumIdealNormIdealLtPred x v ≤ Real.posLog (FinitePlace.mk v x) := by
  unfold IsPrimeSpectrumIdealNormIdealLtPred
  split_ifs with h
  · exact ideal_norm_ideal_le_of_fin_place_lem_38 v h
  · exact Real.posLog_nonneg

omit [NumberField K] in
private lemma supp_mem_of_ideal_lem_22 {f g : HeightOneSpectrum (𝓞 K) → ℝ}
    (hf : ∀ v, 0 ≤ f v) (h : ∀ v, f v ≤ g v) : Function.support f ⊆ Function.support g :=
  fun v core_arithmetic_eq_lem_15176 ↦ ((lt_of_le_of_ne (hf v) (Ne.symm core_arithmetic_eq_lem_15176)).trans_le (h v)).ne'

private lemma supp_finite_lem {y : K} (hy : y ≠ 0) :
    (Function.support (valDef_12 y)).Finite :=
  (prime_spectrum_fin_place_supp_finite_lem y⁻¹).subset
    (supp_mem_of_ideal_lem_22 (prime_spectrum_le_lem_8 y) (fin_place_le_of_prime_spectrum_lem_4 hy))

private lemma log_height_supp_sum_ne_zero_lem (x : K) : (Function.support (IsPrimeSpectrumIdealNormIdealLtPred x)).Finite :=
  (prime_spectrum_fin_place_supp_finite_lem x).subset (supp_mem_of_ideal_lem_22 (witt_subspace_ne_zero_of_prime_spectrum_lem x) (fin_place_le_of_prime_spectrum_lem_2 x))

private lemma log_height_sum_le_lem_2 {y : K} (hy : y ≠ 0) :
    ∑ᶠ v, valDef_12 y v ≤ logHeight₁ y := by
  calc ∑ᶠ v, valDef_12 y v
      ≤ ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y⁻¹) :=
        finsum_le_finsum (supp_finite_lem hy) (prime_spectrum_fin_place_supp_finite_lem y⁻¹)
          (fin_place_le_of_prime_spectrum_lem_4 hy)
    _ ≤ logHeight₁ y⁻¹ := fin_place_log_height_le_of_sum_lem_4 y⁻¹
    _ = logHeight₁ y := logHeight₁_inv y

private lemma prime_spectrum_log_height_ideal_norm_ne_zero_lem (x : K) : ∑ᶠ v, IsPrimeSpectrumIdealNormIdealLtPred x v ≤ logHeight₁ x :=
  (finsum_le_finsum (log_height_supp_sum_ne_zero_lem x) (prime_spectrum_fin_place_supp_finite_lem x)
    (fin_place_le_of_prime_spectrum_lem_2 x)).trans (fin_place_log_height_le_of_sum_lem_4 x)

private lemma log_height_ideal_norm_le_of_prime_spectrum_val_lem {y : K} (hy : y ≠ 0) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.valuation K y ≤ WithZero.exp (-2)) :
    ∑ᶠ v, valDef_12 y v + log (Ideal.absNorm w.asIdeal : ℝ) ≤ logHeight₁ y := by
  classical
  set g : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ Real.posLog (FinitePlace.mk v y⁻¹)
  set S := (prime_spectrum_fin_place_supp_finite_lem y⁻¹).toFinset
  have hlt : w.valuation K y < 1 :=
    hw.trans_lt (WithZero.exp_lt_one_iff.mpr (by norm_num))
  have core_arithmetic_exists_lem_718 : 2 * log (Ideal.absNorm w.asIdeal : ℝ) ≤ g w := by
    have := fin_place_ideal_norm_le_of_prime_spectrum_val_lem_18 w hy 2 (by simpa using hw)
    rw [Nat.cast_ofNat] at this
    exact this
  have h_step_hyp_60128 : w ∈ S := by
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    exact ((mul_pos two_pos (ideal_norm_ideal_lt_of_fin_place_lem_2 w)).trans_le core_arithmetic_exists_lem_718).ne'
  have h_step_hyp_3496 : Function.support (valDef_12 y) ⊆ S := by
    rw [Set.Finite.coe_toFinset]
    exact supp_mem_of_ideal_lem_22 (prime_spectrum_le_lem_8 y) (fin_place_le_of_prime_spectrum_lem_4 hy)
  have h_step_hyp_2866 : Function.support g ⊆ S := by rw [Set.Finite.coe_toFinset]
  rw [finsum_eq_finsetSum_of_support_subset _ h_step_hyp_3496, ← Finset.add_sum_erase S _ h_step_hyp_60128]
  have hsum : ∑ v ∈ S, g v ≤ logHeight₁ y := by
    rw [← finsum_eq_finsetSum_of_support_subset _ h_step_hyp_2866, ← logHeight₁_inv y]
    exact fin_place_log_height_le_of_sum_lem_4 y⁻¹
  rw [← Finset.add_sum_erase S _ h_step_hyp_60128] at hsum
  have h_prod_mem_hyp_4 : ∑ v ∈ S.erase w, valDef_12 y v ≤ ∑ v ∈ S.erase w, g v :=
    Finset.sum_le_sum fun v _ ↦ fin_place_le_of_prime_spectrum_lem_4 hy v
  have hzw : valDef_12 y w = log (Ideal.absNorm w.asIdeal : ℝ) := by
    simp only [valDef_12, hlt, ↓reduceIte]
  linarith

private lemma ideal_norm_ideal_le_of_prime_spectrum_lem_64 {p : ℕ} (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K))
    (h : (p : 𝓞 K) ∈ w.asIdeal) : p ≤ Ideal.absNorm w.asIdeal := by
  have hdvd : Ideal.absNorm w.asIdeal ∣ p ^ finrank ℤ (𝓞 K) := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast] at h1
    simpa using h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hk
    exact w.isPrime.ne_top hk
  rw [hk]
  exact Nat.le_self_pow core_arithmetic_exists_lem_758 p

private lemma log_height_finrank_log_le_lem_24 (n : ℕ) :
    logHeight₁ (n : K) ≤ n * (finrank ℚ K * log 2) := by
  have absDef_436 : ((totalWeight K : ℕ) : ℝ) = finrank ℚ K := by
    exact_mod_cast totalWeight_eq_finrank K
  induction n with
  | zero => simp
  | succ n ih =>
    have h := logHeight₁_add_le (n : K) 1
    rw [logHeight₁_one, absDef_436] at h
    push_cast
    linarith

private lemma log_height_finrank_le_lem_54 (x : K) (i : ℕ) :
    logHeight₁ (x - i) ≤ logHeight₁ x + (i + 1) * (finrank ℚ K * log 2) := by
  have absDef_436 : ((totalWeight K : ℕ) : ℝ) = finrank ℚ K := by
    exact_mod_cast totalWeight_eq_finrank K
  have h := logHeight₁_add_le x (-(i : K))
  rw [logHeight₁_neg, absDef_436, ← sub_eq_add_neg] at h
  have hi := log_height_finrank_log_le_lem_24 (K := K) i
  linarith

private lemma ideal_norm_ideal_le_of_prime_spectrum_lem_4 (x : K) (J : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    (if 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      IsPrimeSpectrumIdealNormIdealLtPred x v + ∑ i ∈ range J, valDef_12 (x - i) v := by
  have hsum : 0 ≤ ∑ i ∈ range J, valDef_12 (x - i) v :=
    Finset.sum_nonneg fun i _ ↦ prime_spectrum_le_lem_8 _ v
  split_ifs with h
  · rcases h with h | h
    · have : IsPrimeSpectrumIdealNormIdealLtPred x v = log (Ideal.absNorm v.asIdeal : ℝ) := by
        simp only [IsPrimeSpectrumIdealNormIdealLtPred, h, ↓reduceIte]
      linarith
    · rw [map_prod] at h
      obtain ⟨i, hi, hlt⟩ : ∃ i ∈ range J, v.valuation K (x - i) < 1 := by
        by_contra! IsSumExistsPred28
        exact (Finset.one_le_prod IsSumExistsPred28).not_gt h
      have h1 : valDef_12 (x - i) v = log (Ideal.absNorm v.asIdeal : ℝ) := by
        simp only [valDef_12, hlt, ↓reduceIte]
      have h2 := Finset.single_le_sum (f := fun j : ℕ ↦ valDef_12 (x - (j : K)) v)
        (fun j _ ↦ prime_spectrum_le_lem_8 (x - (j : K)) v) hi
      have h3 := witt_subspace_ne_zero_of_prime_spectrum_lem x v
      linarith
  · linarith [witt_subspace_ne_zero_of_prime_spectrum_lem x v]

private lemma prime_spectrum_ideal_norm_ideal_le_lem_30 (x : K) (J : ℕ) (hx : ∀ i < J, x ≠ (i : K)) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 K))
        (_ : 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1),
        log (Ideal.absNorm v.asIdeal : ℝ)) ≤
      ∑ᶠ v, IsPrimeSpectrumIdealNormIdealLtPred x v + ∑ i ∈ range J, ∑ᶠ v, valDef_12 (x - i) v := by
  have coeff_ne_zero_of_val_lem : ∀ i ∈ range J, x - (i : K) ≠ 0 := fun i hi ↦
    sub_ne_zero.mpr (hx i (Finset.mem_range.mp hi))
  have hz : ∀ i ∈ range J, (Function.support fun v ↦ valDef_12 (x - i) v).Finite :=
    fun i hi ↦ supp_finite_lem (coeff_ne_zero_of_val_lem i hi)
  have h_supp_sum_mem_hyp_4 : (Function.support fun v ↦ ∑ i ∈ range J, valDef_12 (x - i) v).Finite := by
    refine ((range J).finite_toSet.biUnion fun i hi ↦ hz i hi).subset fun v core_arithmetic_eq_lem_15176 ↦ ?_
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hnot
    exact core_arithmetic_eq_lem_15176 (Finset.sum_eq_zero fun i hi ↦ hnot i hi)
  have hG : (Function.support fun v ↦
      IsPrimeSpectrumIdealNormIdealLtPred x v + ∑ i ∈ range J, valDef_12 (x - i) v).Finite :=
    ((log_height_supp_sum_ne_zero_lem x).union h_supp_sum_mem_hyp_4).subset (Function.support_add _ _)
  rw [← finsum_sum_comm (range J) (fun v i ↦ valDef_12 (x - i) v) hz,
    ← finsum_add_distrib (log_height_supp_sum_ne_zero_lem x) h_supp_sum_mem_hyp_4]
  simp_rw [finsum_eq_if]
  refine finsum_le_finsum (hG.subset (supp_mem_of_ideal_lem_22 (fun v ↦ ?_) (ideal_norm_ideal_le_of_prime_spectrum_lem_4 x J)))
    hG (ideal_norm_ideal_le_of_prime_spectrum_lem_4 x J)
  split_ifs
  exacts [(ideal_norm_ideal_lt_of_fin_place_lem_2 v).le, le_rfl]

private lemma log_height_sum_le_of_prime_spectrum_ideal_lem {x : K} {i J : ℕ} (hi : i < J)
    (hx : ∀ i < J, x ≠ (i : K)) {I : Finset ℕ} {P : ℝ} (hP : 0 < P)
    (hw : ∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
      (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) :
    ∑ᶠ v, valDef_12 (x - i) v + (if i ∈ I then log P else 0) ≤ logHeight₁ (x - i) := by
  have coeff_ne_zero_of_val_lem : x - (i : K) ≠ 0 := sub_ne_zero.mpr (hx i hi)
  split_ifs with hI
  · obtain ⟨p, w, hp, hPp, h_eq_hyp_6708, zmodDef_48⟩ := hw i hI
    have h1 := log_height_ideal_norm_le_of_prime_spectrum_val_lem coeff_ne_zero_of_val_lem w zmodDef_48
    have h2 : log P ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
      Real.log_le_log hP (hPp.trans (by exact_mod_cast ideal_norm_ideal_le_of_prime_spectrum_lem_64 hp w h_eq_hyp_6708))
    linarith
  · simpa using log_height_sum_le_lem_2 coeff_ne_zero_of_val_lem

theorem witt_subspace_eq_lem_1882 : IsArtinGaloisEqPred178 := by
  intro PolynomialRingsPointsNs h_step_hyp_42160 s J K _ _ hs x I P hJP hIJ hx hw
  set matrix_linear_eq_zero_lem_310 : ℤ[X] := ∏ i ∈ range J, (X - C (i : ℤ)) with hQz
  set Q : ℚ[X] := ∏ i ∈ range J, (X - C (i : ℚ)) with hQ
  have mvpoly_poly_coeff_eq_lem_106 : matrix_linear_eq_zero_lem_310.map (Int.castRingHom ℚ) = Q := by
    simp [hQz, hQ, Polynomial.map_prod]
  have hsep : Q.Separable :=
    separable_prod_X_sub_C_iff'.mpr fun a _ b _ hab ↦ by exact_mod_cast hab
  have IsPolyCoeffNatDegLePred6 : Q.natDegree = J := by
    rw [hQ, natDegree_finsetProd_X_sub_C_eq_card, card_range]
  have h_nat_deg_eq_hyp_26 : matrix_linear_eq_zero_lem_310.natDegree = J := by
    rw [← IsPolyCoeffNatDegLePred6, ← mvpoly_poly_coeff_eq_lem_106, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have hC₀ := h_step_hyp_42160 matrix_linear_eq_zero_lem_310 (mvpoly_poly_coeff_eq_lem_106 ▸ hsep) (J ^ J) s 0 (coeff_abs_prod_le_lem_4 J)
  rw [mvpoly_poly_coeff_eq_lem_106, h_nat_deg_eq_hyp_26] at hC₀
  set C₀ : ℝ := ((PolynomialRingsPointsNs J (J ^ J) s 0 : ℕ) : ℝ) with h_step_hyp_2766
  suffices key : (#I : ℝ) * log P / s ≤
      3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + (C₀ + J * J * log 2) by
    have diff_on_diff_exists_lem_8 : log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h_le_hyp_4674 : (J : ℝ) * J * log 2 ≤ J * J :=
      mul_le_of_le_one_right (by positivity) diff_on_diff_exists_lem_8
    unfold linearRecurrenceDef_46
    push_cast
    linarith
  have hP : 0 < P := (Nat.cast_nonneg J).trans_lt hJP
  have hd : (0 : ℝ) < s := by rw [← hs]; exact_mod_cast Module.finrank_pos
  have hQx : aeval x Q = ∏ i ∈ range J, (x - i) := by
    simp [hQ, map_prod]
  have h_ne_zero_hyp_636 : aeval x Q ≠ 0 := by
    rw [hQx]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr (hx i (Finset.mem_range.mp hi))
  have h_step_hyp_45128 := hC₀ K hs x h_ne_zero_hyp_636
  simp only [IsPolyCoeffNatDegLePred6, Nat.cast_zero, zero_add, div_one] at h_step_hyp_45128
  have h_step_hyp_56414 := prime_spectrum_ideal_norm_ideal_le_lem_30 x J hx
  have h_step_hyp_59630 := prime_spectrum_log_height_ideal_norm_ne_zero_lem x
  have h_step_hyp_61362 :
      ∑ i ∈ range J, (∑ᶠ v, valDef_12 (x - i) v + (if i ∈ I then log P else 0)) ≤
        ∑ i ∈ range J, logHeight₁ (x - i) :=
    Finset.sum_le_sum fun i hi ↦
      log_height_sum_le_of_prime_spectrum_ideal_lem (Finset.mem_range.mp hi) hx hP hw
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hIJ,
    Finset.sum_const, nsmul_eq_mul] at h_step_hyp_61362
  have h_log_height_sum_hyp : ∑ i ∈ range J, logHeight₁ (x - i) ≤
      ∑ i ∈ range J, (logHeight₁ x + J * (s * log 2)) := by
    refine Finset.sum_le_sum fun i hi ↦ (log_height_finrank_le_lem_54 x i).trans ?_
    have h_step_hyp_1844 : (i : ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.mp hi
    rw [hs]
    have : 0 ≤ (s : ℝ) * log 2 := mul_nonneg hd.le (Real.log_nonneg one_le_two)
    nlinarith
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at h_log_height_sum_hyp
  unfold IsPrimeSpectrumIdealNormIdealLtPred4 at h_step_hyp_45128
  unfold ht at h_step_hyp_45128 ⊢
  rw [hQx, hs] at h_step_hyp_45128
  rw [hs]
  set T := ∑ᶠ (v : HeightOneSpectrum (𝓞 K))
    (_ : 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1),
    log (Ideal.absNorm v.asIdeal : ℝ)
  set H := logHeight₁ x
  set L := log |(discr K : ℝ)|
  have h_le_hyp_2704 : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with matrix_eq_zero_lem_168 | matrix_eq_zero_lem_168
    · simp [matrix_eq_zero_lem_168]
    · exact mul_nonneg (Nat.cast_nonneg J) (Real.log_nonneg (by
        have : (1 : ℝ) ≤ J := by exact_mod_cast matrix_eq_zero_lem_168
        linarith))
  have e1 : ((J : ℝ) - 1 - 1) * H ≤ T + L + C₀ * s := by
    have h := mul_le_mul_of_nonneg_right h_step_hyp_45128 hd.le
    have witt_subspace_eq_lem_336 : ((J : ℝ) - 1 - 1) * (H / s) * s = ((J : ℝ) - 1 - 1) * H := by field_simp
    have core_arithmetic_exists_lem_182 : (T / s + (L / s + C₀)) * s = T + L + C₀ * s := by field_simp; ring
    linarith
  rw [div_le_iff₀ hd]
  have matrix_linear_ne_zero_lem_334 : (3 * (H / s) + J * log (2 * J) + L / s + (C₀ + J * J * log 2)) * s =
      3 * H + J * log (2 * J) * s + L + C₀ * s + J * J * log 2 * s := by
    field_simp
    ring
  have hJs : 0 ≤ (J : ℝ) * log (2 * J) * s := mul_nonneg h_le_hyp_2704 hd.le
  rw [matrix_linear_ne_zero_lem_334]
  nlinarith

end Corollaries.ArtinGaloisNs2296
