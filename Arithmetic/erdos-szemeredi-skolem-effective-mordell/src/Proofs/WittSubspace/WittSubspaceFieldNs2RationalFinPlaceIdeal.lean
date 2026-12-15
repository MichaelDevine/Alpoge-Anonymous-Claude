module
public import Proofs.AbelianHeights.DataWittPoly

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.WittSubspaceFieldNs2

open MvPolynomial NumberField Height Module CoreArithmeticNs3828

section WittSubspaceNs360

variable {K : Type} [Field K] [NumberField K]

variable (K) in
def IsFinPlaceIdealAbsExistsPred (S : Finset ℕ) : Set (FinitePlace K) :=
  {w | ∃ q ∈ S, (q : 𝓞 K) ∈ w.maximalIdeal.asIdeal}

def padicValLogSumDef (S : Finset ℕ) (z : ℚ) : ℝ := ∑ q ∈ S, (padicValRat q z : ℝ) * Real.log q

def finPlaceLogSumDef (S : Finset ℕ) (β : K) : ℝ :=
  ∑ᶠ (w : FinitePlace K) (_ : w ∈ IsFinPlaceIdealAbsExistsPred K S), Real.log (w β)

def infPlaceLogSumDef {ι : Type} (x : ι → K) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ i, v (x i))

def IsFinPlaceIdealLogExistsPred {ι : Type} (S : Finset ℕ) (x : ι → K) : ℝ :=
  ∑ᶠ (w : FinitePlace K) (_ : w ∈ IsFinPlaceIdealAbsExistsPred K S), Real.log (⨆ i, w (x i))

lemma ideal_prime_mem_of_fin_place_lem (w : FinitePlace K) :
    ∃ q : ℕ, q.Prime ∧ (q : 𝓞 K) ∈ w.maximalIdeal.asIdeal := by
  have hP : w.maximalIdeal.asIdeal.IsPrime := w.maximalIdeal.isPrime
  have key : ∀ n : ℕ, n ≠ 0 → (n : 𝓞 K) ∈ w.maximalIdeal.asIdeal →
      ∃ q : ℕ, q.Prime ∧ (q : 𝓞 K) ∈ w.maximalIdeal.asIdeal := by
    intro n
    induction n using Nat.recOnMul with
    | zero => exact fun h => absurd rfl h
    | one =>
      intro _ h
      exact absurd (w.maximalIdeal.asIdeal.eq_top_of_isUnit_mem h (by simp)) hP.ne_top
    | prime p hp => exact fun _ h => ⟨p, hp, h⟩
    | mul a b ha hb =>
      intro hab h
      rw [Nat.cast_mul] at h
      rcases hP.mem_or_mem h with h | h
      · exact ha (left_ne_zero_of_mul hab) h
      · exact hb (right_ne_zero_of_mul hab) h
  exact key _ (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨_, mem_nonZeroDivisors_of_ne_zero
    w.maximalIdeal.ne_bot⟩) (Ideal.absNorm_mem _)

lemma witt_subspace_finite_of_prime_lem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    (IsFinPlaceIdealAbsExistsPred K S).Finite := by
  have h : IsFinPlaceIdealAbsExistsPred K S ⊆
      ⋃ q ∈ S, Function.mulSupport (fun w : FinitePlace K => w ((q : 𝓞 K) : K)) := by
    rintro w ⟨q, hq, hw⟩
    refine Set.mem_biUnion hq ?_
    rw [Function.mem_mulSupport, ← FinitePlace.norm_embedding_eq]
    exact ((FinitePlace.norm_lt_one_iff_mem K w.maximalIdeal (q : 𝓞 K)).2 hw).ne
  refine (S.finite_toSet.biUnion fun q hq => ?_).subset h
  exact FinitePlace.hasFiniteMulSupport_int (K := K)
    (Nat.cast_ne_zero.mpr (hS q hq).ne_zero)

lemma prime_spectrum_ideal_eq_of_fin_place_lem (w : FinitePlace K) (β : K) :
    w β = (WithZeroMulInt.toNNReal (ne_zero_of_lt
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal))
      (w.maximalIdeal.valuation K β) : ℝ) := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding']

lemma ideal_val_iff_of_fin_place_lem_16 (w : FinitePlace K) (β : K) :
    w β ≤ 1 ↔ w.maximalIdeal.valuation K β ≤ 1 := by
  rw [prime_spectrum_ideal_eq_of_fin_place_lem, ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)

lemma ideal_val_iff_of_fin_place_lem_20 (w : FinitePlace K) (β : K) :
    w β = 1 ↔ w.maximalIdeal.valuation K β = 1 := by
  rw [prime_spectrum_ideal_eq_of_fin_place_lem, ← NNReal.coe_one, NNReal.coe_inj]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ _
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal).ne'

lemma witt_subspace_eq_of_fin_place_ideal_lem_4 {ι : Type} [Finite ι] {q : ℕ} {x : ι → K}
    (hx : IsPrimeSpectrumIdealValExistsPred q x) (w : FinitePlace K) (hw : (q : 𝓞 K) ∈ w.maximalIdeal.asIdeal) :
    ⨆ i, w (x i) = 1 := by
  obtain ⟨hle, i, hi⟩ := hx w.maximalIdeal hw
  have : Nonempty ι := ⟨i⟩
  refine le_antisymm (ciSup_le fun j => (ideal_val_iff_of_fin_place_lem_16 w _).2 (hle j)) ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove i ((ideal_val_iff_of_fin_place_lem_20 w _).2 hi).ge

end WittSubspaceNs360

section Rational

lemma log_le_of_prime_lem_16 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {X : ℚ}
    (h_ne_zero_hyp_1680 : X ≠ 0) : padicValLogSumDef S X ≤ Real.log (padicValProdDef S X.num) := by
  unfold padicValLogSumDef padicValProdDef
  push_cast
  rw [Real.log_prod fun q hq => pow_ne_zero _ (by exact_mod_cast (hS q hq).ne_zero)]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Real.log_pow]
  have core_arithmetic_eq_lem_15176 : (padicValRat q X : ℝ) =
      (padicValInt q X.num : ℝ) - (padicValNat q X.den : ℝ) := by
    simp only [padicValRat_def, Int.cast_sub, Int.cast_natCast]
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (hS q hq).one_lt.le)
  rw [core_arithmetic_eq_lem_15176]
  nlinarith [Nat.cast_nonneg (α := ℝ) (padicValNat q X.den)]

lemma witt_subspace_eq_of_prime_lem_76 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {x y : ℚ} (hx : x ≠ 0)
    (hy : y ≠ 0) : padicValLogSumDef S (x * y) = padicValLogSumDef S x + padicValLogSumDef S y := by
  unfold padicValLogSumDef
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have := Fact.mk (hS q hq)
  rw [padicValRat.mul hx hy]
  push_cast
  ring

lemma witt_subspace_eq_of_prime_lem_138 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {x y : ℚ} (hx : x ≠ 0)
    (hy : y ≠ 0) : padicValLogSumDef S (x / y) = padicValLogSumDef S x - padicValLogSumDef S y := by
  unfold padicValLogSumDef
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have := Fact.mk (hS q hq)
  rw [padicValRat.div hx hy]
  push_cast
  ring

lemma witt_subspace_eq_of_prime_lem_128 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {x : ℚ} (_hx : x ≠ 0) (k : ℕ) :
    padicValLogSumDef S (x ^ k) = k * padicValLogSumDef S x := by
  unfold padicValLogSumDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have := Fact.mk (hS q hq)
  rw [padicValRat.pow]
  push_cast
  ring

lemma padic_val_log_le_of_prime_lem_4 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (c : ℕ) :
    ∑ q ∈ S, (padicValNat q c : ℝ) * Real.log q ≤ Real.log c ∧
      (c.primeFactors ⊆ S →
        ∑ q ∈ S, (padicValNat q c : ℝ) * Real.log q = Real.log c) := by
  have diff_on_diff_exists_lem_8 : Real.log c = ∑ p ∈ c.primeFactors, (padicValNat p c : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.factorization_def c (Nat.prime_of_mem_primeFactors hp)]
  have witt_subspace_eq_zero_lem_174 : ∀ q ∈ S, q ∉ S ∩ c.primeFactors →
      (padicValNat q c : ℝ) * Real.log q = 0 := by
    intro q hq hq'
    have hq'' : q ∉ c.primeFactors := fun h => hq' (Finset.mem_inter.mpr ⟨hq, h⟩)
    have : padicValNat q c = 0 := by
      rw [← Nat.factorization_def c (hS q hq)]
      exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [this]
  have hsplit : ∑ q ∈ S, (padicValNat q c : ℝ) * Real.log q =
      ∑ q ∈ S ∩ c.primeFactors, (padicValNat q c : ℝ) * Real.log q :=
    (Finset.sum_subset Finset.inter_subset_left witt_subspace_eq_zero_lem_174).symm
  refine ⟨?_, fun hsub => ?_⟩
  · rw [hsplit, diff_on_diff_exists_lem_8]
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p hp _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
  · rw [hsplit, diff_on_diff_exists_lem_8, Finset.inter_eq_right.mpr hsub]

lemma log_eq_of_prime_lem_4 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {n : ℤ} (hn : 0 < n)
    (hdvd : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ∈ S) : padicValLogSumDef S n = Real.log n := by
  have hcast : (n : ℝ) = (n.natAbs : ℝ) := by
    rw [Nat.cast_natAbs]
    simp [abs_of_pos hn]
  unfold padicValLogSumDef
  simp only [padicValRat.of_int, padicValInt, Int.cast_natCast]
  rw [hcast]
  refine (padic_val_log_le_of_prime_lem_4 hS n.natAbs).2 fun p hp => ?_
  exact hdvd p (Nat.prime_of_mem_primeFactors hp)
    (Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp))

lemma log_le_of_padic_val_prime_lem_2 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {m : ℤ} (_hm : 0 < m)
    {c₀ : ℕ} (h : ∀ q ∈ S, padicValInt q m ≤ padicValNat q c₀) :
    padicValLogSumDef S m ≤ Real.log (c₀ + 1) := by
  unfold padicValLogSumDef
  simp only [padicValRat.of_int, padicValInt, Int.cast_natCast]
  calc ∑ q ∈ S, (padicValNat q m.natAbs : ℝ) * Real.log q
        ≤ ∑ q ∈ S, (padicValNat q c₀ : ℝ) * Real.log q := by
        refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_
          (Real.log_nonneg (by exact_mod_cast (hS q hq).one_lt.le))
        have := h q hq
        simp only [padicValInt] at this
        exact_mod_cast this
    _ ≤ Real.log (c₀ + 1) := by
        rcases Nat.eq_zero_or_pos c₀ with rfl | hc
        · simp
        · calc _ ≤ Real.log c₀ := (padic_val_log_le_of_prime_lem_4 hS c₀).1
            _ ≤ Real.log (c₀ + 1) := Real.log_le_log (by exact_mod_cast hc) (by linarith)

end Rational

section Norms

variable {K : Type} [Field K] [NumberField K]

lemma witt_subspace_eq_of_fin_place_ideal_lem_6 (w : FinitePlace K) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h_eq_hyp_6708 : (p : 𝓞 K) ∈ w.maximalIdeal.asIdeal) (hqw : (q : 𝓞 K) ∈ w.maximalIdeal.asIdeal) :
    p = q := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).2 coeff_ne_zero_of_val_lem)
  apply w.maximalIdeal.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : ((u * p + v * q : ℤ) : 𝓞 K) = 1 := by rw [huv]; simp
  rw [← h1]
  push_cast
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h_eq_hyp_6708) (Ideal.mul_mem_left _ _ hqw)

open Classical in
lemma padic_val_ideal_norm_mem_of_fin_place_prime_lem (w : FinitePlace K) {q : ℕ} (hq : q.Prime) :
    (padicValNat q (Ideal.absNorm w.maximalIdeal.asIdeal) : ℝ) * Real.log q =
      if (q : 𝓞 K) ∈ w.maximalIdeal.asIdeal then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  obtain ⟨p, hp, h_eq_hyp_6708⟩ := ideal_prime_mem_of_fin_place_lem w
  have hdvd : Ideal.absNorm w.maximalIdeal.asIdeal ∣ p ^ finrank ℚ K := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h_eq_hyp_6708)
    rw [Ideal.absNorm_span_singleton] at h1
    have h2 : Algebra.norm ℤ (p : 𝓞 K) = (p : ℤ) ^ finrank ℚ K := by
      rw [← map_natCast (algebraMap ℤ (𝓞 K)) p, Algebra.norm_algebraMap,
        RingOfIntegers.rank]
    rwa [h2, Int.natAbs_pow, Int.natAbs_natCast] at h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  rw [hk]
  split_ifs with hqw
  · obtain rfl := witt_subspace_eq_of_fin_place_ideal_lem_6 w hq hp hqw h_eq_hyp_6708
    have := Fact.mk hq
    rw [padicValNat.prime_pow]
    push_cast
    rw [Real.log_pow]
  · have hqp : q ≠ p := fun h => hqw (h ▸ h_eq_hyp_6708)
    have := Fact.mk hq
    have := Fact.mk hp
    rw [padicValNat.pow, padicValNat_primes hqp]
    simp

lemma padic_val_sum_mem_of_prime_lem_4 {ι : Type} (q : ℕ) [Fact q.Prime] (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat q (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValNat.mul (hf i (by simp))
      (Finset.prod_ne_zero_iff.mpr fun j hj => hf j (by simp [hj])),
      ih fun j hj => hf j (by simp [hj])]

lemma fin_place_padic_val_mem_of_prime_lem_2 {q : ℕ} (hq : q.Prime) {x : 𝓞 K} (hx : x ≠ 0) :
    (padicValRat q (Algebra.norm ℚ (x : K)) : ℝ) * Real.log q =
      -∑ᶠ (w : FinitePlace K) (_ : w ∈ IsFinPlaceIdealAbsExistsPred K {q}), Real.log (w x) := by
  classical
  have := Fact.mk hq
  have hI : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  set a : FinitePlace K → ℕ := fun w => Ideal.absNorm w.maximalIdeal.asIdeal ^
    multiplicity w.maximalIdeal.asIdeal (Ideal.span {x}) with h_step_hyp_7092
  have matrix_eq_lem_2288 : (Function.mulSupport a).Finite :=
    FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity hI (fun I => Ideal.absNorm I)
  have hfI := FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity hI (fun I : Ideal (𝓞 K) => I)
  have hnorm : Ideal.absNorm (Ideal.span {x}) = ∏ i ∈ matrix_eq_lem_2288.toFinset, a i := by
    rw [← finprod_eq_prod a matrix_eq_lem_2288]
    conv_lhs => rw [← FinitePlace.finprod_finitePlace_pow_multiplicity hI]
    rw [map_finprod Ideal.absNorm hfI]
    simp [h_step_hyp_7092, map_pow]
  have hwa : ∀ w : FinitePlace K, w x * (a w : ℝ) = 1 := fun w => by
    simpa [h_step_hyp_7092] using FinitePlace.apply_mul_absNorm_pow_eq_one w hx
  have ha0 : ∀ w, a w ≠ 0 := fun w h => by simpa [h] using hwa w
  have diff_on_diff_exists_lem_8 : ∀ w : FinitePlace K, Real.log (a w) = -Real.log (w x) := fun w => by
    have h1 := congrArg Real.log (hwa w)
    rw [Real.log_mul (left_ne_zero_of_mul_eq_one (hwa w)) (by exact_mod_cast ha0 w),
      Real.log_one] at h1
    linarith
  have hlhs : (padicValRat q (Algebra.norm ℚ (x : K)) : ℝ) =
      ∑ i ∈ matrix_eq_lem_2288.toFinset, (padicValNat q (a i) : ℝ) := by
    rw [← Algebra.coe_norm_int, padicValRat.of_int, padicValInt, ← Ideal.absNorm_span_singleton,
      hnorm, padic_val_sum_mem_of_prime_lem_4 q _ _ fun i _ => ha0 i]
    rw [Int.cast_natCast, Nat.cast_sum]
  have h_abs_hyp_36 : ∀ w : FinitePlace K, (padicValNat q (a w) : ℝ) * Real.log q =
      if (q : 𝓞 K) ∈ w.maximalIdeal.asIdeal then -Real.log (w x) else 0 := fun w => by
    have hN : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 :=
      (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)).ne'
    rw [← diff_on_diff_exists_lem_8, h_step_hyp_7092]
    dsimp only
    rw [padicValNat.pow]
    push_cast
    rw [mul_assoc, padic_val_ideal_norm_mem_of_fin_place_prime_lem w hq, Real.log_pow]
    split_ifs <;> simp
  rw [hlhs, Finset.sum_mul, Finset.sum_congr rfl fun w _ => h_abs_hyp_36 w, ← Finset.sum_filter,
    Finset.sum_neg_distrib, neg_inj]
  symm
  apply finsum_mem_eq_sum_of_inter_support_eq
  · ext w
    simp only [Set.mem_inter_iff, Function.mem_support, Finset.coe_filter, Set.mem_ofPred_eq,
      IsFinPlaceIdealAbsExistsPred, Finset.mem_singleton, exists_eq_left]
    refine ⟨fun ⟨hq', coeff_ne_zero_of_val_lem⟩ => ⟨⟨?_, hq'⟩, coeff_ne_zero_of_val_lem⟩,
      fun ⟨⟨_, hq'⟩, coeff_ne_zero_of_val_lem⟩ => ⟨hq', coeff_ne_zero_of_val_lem⟩⟩
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    intro h
    apply coeff_ne_zero_of_val_lem
    have h2 := hwa w
    rw [h, Nat.cast_one, mul_one] at h2
    rw [h2, Real.log_one]

lemma fin_place_padic_val_mem_of_prime_lem {q : ℕ} (hq : q.Prime) {β : K} (hβ : β ≠ 0) :
    (padicValRat q (Algebra.norm ℚ β) : ℝ) * Real.log q =
      -∑ᶠ (w : FinitePlace K) (_ : w ∈ IsFinPlaceIdealAbsExistsPred K {q}), Real.log (w β) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) β
  have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hβ
  have hfin : (IsFinPlaceIdealAbsExistsPred K {q}).Finite := witt_subspace_finite_of_prime_lem (by simpa using hq)
  have := Fact.mk hq
  have h_step_hyp_62530 : Algebra.norm ℚ (a : K) ≠ 0 := by simpa using ha0
  have h_le_hyp_4398 : Algebra.norm ℚ (b : K) ≠ 0 := by simpa using polynomial_rings_eq_lem_496
  have hwa : ∀ w : FinitePlace K, w (a : K) ≠ 0 := fun w => by simpa using ha0
  have hwb : ∀ w : FinitePlace K, w (b : K) ≠ 0 := fun w => by simpa using polynomial_rings_eq_lem_496
  have log_height_le_lem_26 : Algebra.norm ℚ ((a : K) / b) =
      Algebra.norm ℚ (a : K) / Algebra.norm ℚ (b : K) := by
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, ← div_eq_mul_inv]
  rw [log_height_le_lem_26, padicValRat.div h_step_hyp_62530 h_le_hyp_4398, Int.cast_sub, sub_mul,
    fin_place_padic_val_mem_of_prime_lem_2 hq ha0, fin_place_padic_val_mem_of_prime_lem_2 hq polynomial_rings_eq_lem_496]
  simp_rw [map_div₀, Real.log_div (hwa _) (hwb _)]
  rw [finsum_mem_sub_distrib _ _ hfin]
  ring

lemma witt_subspace_eq_of_prime_lem_30 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {β : K} (hβ : β ≠ 0) :
    padicValLogSumDef S (Algebra.norm ℚ β) = -finPlaceLogSumDef S β := by
  have h_closed_hyp_32 : IsFinPlaceIdealAbsExistsPred K S = ⋃ q ∈ (S : Set ℕ), IsFinPlaceIdealAbsExistsPred K {q} := by
    ext w
    simp [IsFinPlaceIdealAbsExistsPred]
  have hdisj : (S : Set ℕ).PairwiseDisjoint (fun q => IsFinPlaceIdealAbsExistsPred K {q}) := by
    intro p hp q hq hpq
    refine Set.disjoint_left.2 fun w hwp hwq => hpq ?_
    simp only [IsFinPlaceIdealAbsExistsPred, Finset.mem_singleton, exists_eq_left, Set.mem_ofPred_eq] at hwp hwq
    exact witt_subspace_eq_of_fin_place_ideal_lem_6 w (hS p hp) (hS q hq) hwp hwq
  unfold padicValLogSumDef finPlaceLogSumDef
  rw [h_closed_hyp_32, finsum_mem_biUnion hdisj S.finite_toSet fun q hq =>
    witt_subspace_finite_of_prime_lem (by simpa using hS q hq), finsum_mem_coe_finset, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q hq => fin_place_padic_val_mem_of_prime_lem (hS q hq) hβ

lemma log_height_eq_of_fin_place_prime_lem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {ι : Type}
    [Finite ι] {x : ι → K} (hx : x ≠ 0)
    (hout : ∀ w : FinitePlace K, w ∉ IsFinPlaceIdealAbsExistsPred K S → ⨆ i, w (x i) = 1) :
    logHeight x = infPlaceLogSumDef x + IsFinPlaceIdealLogExistsPred S x := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have hfin := witt_subspace_finite_of_prime_lem (K := K) hS
  have core_arithmetic_eq_lem_15176 : ∀ v : InfinitePlace K, 0 < ⨆ i, v (x i) := fun v =>
    lt_of_lt_of_le (v.pos_iff.mpr hj)
      (le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove j)
  have hw : ∀ w : FinitePlace K, 0 < ⨆ i, w (x i) := fun w =>
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj)
      (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove j)
  have h1 : ∏ᶠ w : FinitePlace K, ⨆ i, w (x i) = ∏ w ∈ hfin.toFinset, ⨆ i, w (x i) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun w hw' => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hw' (hout w h)
  have h2 : IsFinPlaceIdealLogExistsPred S x = ∑ w ∈ hfin.toFinset, Real.log (⨆ i, w (x i)) :=
    finsum_mem_eq_finite_toFinset_sum _ hfin
  have hA : Real.log (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) = infPlaceLogSumDef x := by
    rw [Real.log_prod (fun v _ => (pow_pos (core_arithmetic_eq_lem_15176 v) _).ne')]
    simp only [Real.log_pow, infPlaceLogSumDef]
  have hB : Real.log (∏ w ∈ hfin.toFinset, ⨆ i, w (x i)) = IsFinPlaceIdealLogExistsPred S x := by
    rw [Real.log_prod (fun w _ => (hw w).ne'), h2]
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx, h1,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (core_arithmetic_eq_lem_15176 v) _).ne'
      (Finset.prod_pos fun w _ => hw w).ne', hA, hB]

lemma inf_place_log_prop_of_fin_place_prime_lem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {β : K} (hβ : β ≠ 0)
    (hout : ∀ w : FinitePlace K, w ∉ IsFinPlaceIdealAbsExistsPred K S → w β = 1) :
    finPlaceLogSumDef S β = -∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v β) := by
  classical
  have hfin := witt_subspace_finite_of_prime_lem (K := K) hS
  have hP := NumberField.prod_abs_eq_one hβ
  have h1 : ∏ᶠ w : FinitePlace K, w β = ∏ w ∈ hfin.toFinset, w β := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun w hw' => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hw' (hout w h)
  have h2 : finPlaceLogSumDef S β = ∑ w ∈ hfin.toFinset, Real.log (w β) :=
    finsum_mem_eq_finite_toFinset_sum _ hfin
  have core_arithmetic_eq_lem_15176 : ∀ v : InfinitePlace K, 0 < v β := fun v => v.pos_iff.mpr hβ
  have hw : ∀ w : FinitePlace K, 0 < w β := fun w => FinitePlace.pos_iff.mpr hβ
  rw [h1] at hP
  have diff_on_diff_exists_lem_8 := congrArg Real.log hP
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (core_arithmetic_eq_lem_15176 v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod (fun v _ => (pow_pos (core_arithmetic_eq_lem_15176 v) _).ne'),
    Real.log_prod (fun w _ => (hw w).ne')] at diff_on_diff_exists_lem_8
  simp only [Real.log_pow] at diff_on_diff_exists_lem_8
  rw [h2]
  linarith

end Norms

end Arithmetic2.AbelianHeights.WittSubspaceFieldNs2
