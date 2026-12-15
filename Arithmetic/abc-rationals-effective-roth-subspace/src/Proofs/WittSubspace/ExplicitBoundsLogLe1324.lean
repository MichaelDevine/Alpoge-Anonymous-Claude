import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2

namespace ExplicitBounds

open Arithmetic2 (artinGaloisDef)

private theorem log_le_lem_1324 (x : ℤ) : 0 ≤ artinGaloisDef x := Real.log_nonneg (le_max_left _ _)

private theorem log_abs_le_lem_16 {x y : ℤ} (h : |x| ≤ |y|) : artinGaloisDef x ≤ artinGaloisDef y := by
  unfold Arithmetic2.artinGaloisDef
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast h))

private theorem log_abs_le_lem_66 (x y : ℤ) : artinGaloisDef (x * y) ≤ artinGaloisDef x + artinGaloisDef y := by
  unfold Arithmetic2.artinGaloisDef
  rw [← Real.log_mul (by positivity) (by positivity)]
  gcongr
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem log_abs_eq_lem_2 {n : ℕ} (hn : 1 ≤ n) : artinGaloisDef (n : ℤ) = Real.log n := by
  unfold Arithmetic2.artinGaloisDef
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hn)]

private theorem log_prime_supp_ne_zero_lem {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

private theorem log_prime_supp_le_lem {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : artinGaloisDef x ≤ artinGaloisDef y :=
  log_abs_le_lem_16 (log_prime_supp_ne_zero_lem h hy)

private theorem log_prime_eq_lem_4 (n : ℕ) :
    (Function.support fun q : Nat.Primes =>
        (n.factorization q : ℝ) * Real.log (q : ℕ)).Finite ∧
      ∑ᶠ q : Nat.Primes, (n.factorization q : ℝ) * Real.log (q : ℕ) = Real.log n := by
  have hs : (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ))
      ⊆ ↑(n.primeFactors.preimage (fun q : Nat.Primes => (q : ℕ))
        Subtype.val_injective.injOn) := by
    intro q hq
    rw [Finset.mem_coe]
    refine Finset.mem_preimage.mpr ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    exact hq (by simp [h0])
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine (Finset.sum_preimage (fun q : Nat.Primes => (q : ℕ)) n.primeFactors _
    (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    fun p hp hr => (hr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩).elim).trans ?_
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

private def wittSubspaceDef_508 (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

private def IsCoprimeAbsNeZeroPred6 (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

private theorem abs_le_of_coprime_lem_6 {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    wittSubspaceDef_508 m n * m + IsCoprimeAbsNeZeroPred6 m n * n = 1 ∧ 0 ≤ wittSubspaceDef_508 m n ∧
      wittSubspaceDef_508 m n < n ∧ |IsCoprimeAbsNeZeroPred6 m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    rw [Int.emod_def]
    ring
  have h_ne_zero_hyp_608 : 0 ≤ wittSubspaceDef_508 m n := Int.emod_nonneg _ hn'.ne'
  have val_fld_1682 : wittSubspaceDef_508 m n < n := Int.emod_lt_of_pos _ hn'
  have hsum : wittSubspaceDef_508 m n * m + IsCoprimeAbsNeZeroPred6 m n * n = 1 := by
    unfold wittSubspaceDef_508 IsCoprimeAbsNeZeroPred6
    linear_combination m * h2 - h1
  refine ⟨hsum, h_ne_zero_hyp_608, val_fld_1682, ?_⟩
  have hM : 1 ≤ |m| := Int.one_le_abs hm
  have hm1 := le_abs_self m
  have matrix_linear_eq_zero_lem_508 := neg_abs_le m
  have p1 : 0 ≤ wittSubspaceDef_508 m n * (|m| + m) := mul_nonneg h_ne_zero_hyp_608 (by linarith)
  have p2 : 0 ≤ wittSubspaceDef_508 m n * (|m| - m) := mul_nonneg h_ne_zero_hyp_608 (by linarith)
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ ((n : ℤ) - 1 - wittSubspaceDef_508 m n) * |m| := mul_nonneg (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · by_contra! hc
    have matrix_linear_le_lem_512 : 0 ≤ (-|m| - 1 - IsCoprimeAbsNeZeroPred6 m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra! hc
    have matrix_linear_le_lem_512 : 0 ≤ (IsCoprimeAbsNeZeroPred6 m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

section h_step_hyp_42816

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

open Classical in
private noncomputable def IsPrimeExistsPred218 : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter
    fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

private noncomputable def matrixSumZmodDef_4 : ℕ := (IsPrimeExistsPred218 cls a b f).prod (· ^ ·)

private noncomputable def wittSubspaceDef_694 : ℤ := a f / (matrixSumZmodDef_4 cls a b f : ℤ)

private noncomputable def wittSubspaceDef_1058 : ℕ := Int.gcd (wittSubspaceDef_694 cls a b f) b

private noncomputable def wittSubspaceDef_580 : ℤ := wittSubspaceDef_694 cls a b f / (wittSubspaceDef_1058 cls a b f : ℤ)

private noncomputable def IsPrimeSuppExistsPred2 : ℤ := b / (wittSubspaceDef_1058 cls a b f : ℤ)

variable {cls a b f}

private theorem prime_eq_of_supp_lem {p : ℕ} (hp : p ∈ (IsPrimeExistsPred218 cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold IsPrimeExistsPred218 at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

private theorem witt_subspace_eq_lem_548 :
    (matrixSumZmodDef_4 cls a b f).factorization = IsPrimeExistsPred218 cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (prime_eq_of_supp_lem hp).1

private theorem prime_lt_lem_10 : 0 < matrixSumZmodDef_4 cls a b f := by
  unfold matrixSumZmodDef_4 Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (prime_eq_of_supp_lem hp).1.pos _

private theorem witt_subspace_eq_of_prime_lem_78 (q : Nat.Primes) :
    IsPrimeExistsPred218 cls a b (cls q) q =
      (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  classical
  unfold IsPrimeExistsPred218
  rw [Finsupp.filter_apply_pos _ _ ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

private theorem prime_lt_lem_32 (ha : a f ≠ 0) : matrixSumZmodDef_4 cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (prime_lt_lem_10 cls a b f).ne'
    (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [witt_subspace_eq_lem_548, Finsupp.le_def]
  intro p
  unfold IsPrimeExistsPred218
  rw [Finsupp.filter_apply]
  split_ifs
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

private theorem witt_subspace_lt_of_prime_lem_12 {p : ℕ} (hp : p.Prime) (h : p ∣ matrixSumZmodDef_4 cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (matrixSumZmodDef_4 cls a b f).factorization p =
        (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (prime_lt_lem_10 cls a b f).ne' h
  rw [witt_subspace_eq_lem_548] at h1 ⊢
  obtain ⟨_, hc⟩ := prime_eq_of_supp_lem (Finsupp.mem_support_iff.mpr h1.ne')
  classical
  unfold IsPrimeExistsPred218 at h1 ⊢
  rw [Finsupp.filter_apply_pos _ _ ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

private theorem coprime_prop_lem_6 {f f' : φ} (h : f ≠ f') :
    IsCoprime (matrixSumZmodDef_4 cls a b f : ℤ) (matrixSumZmodDef_4 cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun _ hp h1 h2 =>
    h ((witt_subspace_lt_of_prime_lem_12 hp h1).1.symm.trans (witt_subspace_lt_of_prime_lem_12 hp h2).1))

private theorem witt_subspace_prop_of_prime_lem_26 (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (artin_galois_eq_lem_6832 : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    let u := matrixSumZmodDef_4 cls a b f
    let B := IsPrimeSuppExistsPred2 cls a b f
    0 < (u : ℤ) ∧ wittSubspaceDef_580 cls a b f * u * b = B * a f ∧
      wittSubspaceDef_508 (B * d f) u * B * d f + IsCoprimeAbsNeZeroPred6 (B * d f) u * u = 1 ∧
      artinGaloisDef u ≤ artinGaloisDef (a f) ∧ artinGaloisDef (wittSubspaceDef_580 cls a b f) ≤ artinGaloisDef (a f) ∧ artinGaloisDef B ≤ artinGaloisDef b ∧
      artinGaloisDef (wittSubspaceDef_508 (B * d f) u) ≤ artinGaloisDef (a f) ∧
      artinGaloisDef (IsCoprimeAbsNeZeroPred6 (B * d f) u) ≤ artinGaloisDef b + artinGaloisDef (d f) + 1 := by
  intro u B
  have hu : 0 < u := prime_lt_lem_10 cls a b f
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hua : (u : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (prime_lt_lem_32 ha)
  have h_eq_hyp_4600 : wittSubspaceDef_694 cls a b f * u = a f := Int.ediv_mul_cancel hua
  have hg : 0 < wittSubspaceDef_1058 cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hA : wittSubspaceDef_580 cls a b f * wittSubspaceDef_1058 cls a b f = wittSubspaceDef_694 cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : B * wittSubspaceDef_1058 cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have h_ne_zero_hyp_1268 : wittSubspaceDef_694 cls a b f ≠ 0 := by
    rintro h0
    exact ha (by rw [← h_eq_hyp_4600, h0, zero_mul])
  have hB0 : B ≠ 0 := by
    rintro h0
    exact hb (by rw [← hB, h0, zero_mul])
  have h_step_hyp_18248 : B ∣ b := ⟨_, hB.symm⟩
  have hcop : IsCoprime (B * d f) (u : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu matrix_linear_eq_lem_7668 => ?_)
    obtain ⟨hc, hlt, core_arithmetic_le_lem_6836⟩ := witt_subspace_lt_of_prime_lem_12 hp hpu
    change u.factorization p = _ at core_arithmetic_le_lem_6836
    rw [Int.natAbs_mul] at matrix_linear_eq_lem_7668
    rcases (Nat.Prime.dvd_mul hp).mp matrix_linear_eq_lem_7668 with h_step_hyp_24618 | hpd
    · have e1 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr h_ne_zero_hyp_1268) hu.ne')
      have e2 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0) hg.ne')
      have matrix_linear_eq_lem_9940 := congrArg (· p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr h_ne_zero_hyp_1268)
        (Int.natAbs_ne_zero.mpr hb))
      have h_eq_hyp_7398 : (wittSubspaceDef_694 cls a b f).natAbs * u = (a f).natAbs := by
        rw [← h_eq_hyp_4600, Int.natAbs_mul, Int.natAbs_natCast]
      have h_le_hyp_1628 : B.natAbs * wittSubspaceDef_1058 cls a b f = b.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hB
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 matrix_linear_eq_lem_9940
      rw [h_eq_hyp_7398] at e1
      rw [h_le_hyp_1628] at e2
      have matrix_linear_eq_lem_662 := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) h_step_hyp_24618
      have matrix_linear_eq_lem_8308 : min ((wittSubspaceDef_694 cls a b f).natAbs.factorization p)
          (b.natAbs.factorization p) = (wittSubspaceDef_1058 cls a b f).factorization p := matrix_linear_eq_lem_9940.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, h_ne_zero_hyp_608, val_fld_1682, h_eq_hyp_9392⟩ := abs_le_of_coprime_lem_6 (mul_ne_zero hB0 artin_galois_eq_lem_6832) hu hcop
  have h_eventually_hyp_24 : (u : ℤ) ≤ |a f| := (abs_of_pos hu').symm ▸ log_prime_supp_ne_zero_lem hua ha
  refine ⟨hu', ?_, by linear_combination hbz, log_prime_supp_le_lem hua ha,
    log_prime_supp_le_lem ⟨wittSubspaceDef_1058 cls a b f * u, by linear_combination -h_eq_hyp_4600 - (u : ℤ) * hA⟩ ha,
    log_prime_supp_le_lem h_step_hyp_18248 hb, log_abs_le_lem_16 (by rw [abs_of_nonneg h_ne_zero_hyp_608]; linarith), ?_⟩
  · apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hg.ne')
    linear_combination ((u : ℤ) * b) * hA - a f * hB + b * h_eq_hyp_4600
  · calc artinGaloisDef (IsCoprimeAbsNeZeroPred6 (B * d f) u) ≤ artinGaloisDef (B * d f) := log_abs_le_lem_16 h_eq_hyp_9392
      _ ≤ artinGaloisDef B + artinGaloisDef (d f) := log_abs_le_lem_66 _ _
      _ ≤ artinGaloisDef b + artinGaloisDef (d f) + 1 := by linarith [log_prime_supp_le_lem h_step_hyp_18248 hb]

private theorem padic_val_log_le_of_prime_lem_12 [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0)
    (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((matrixSumZmodDef_4 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  have := Fact.mk q.prop
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have core_arithmetic_eq_lem_15176 : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb),
      padicValRat.of_int, padicValRat.of_int, Nat.factorization_def _ q.prop,
      Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [core_arithmetic_eq_lem_15176]; push_cast; ring
    _ ≤ ((matrixSumZmodDef_4 cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        gcongr
        rw [witt_subspace_eq_lem_548, witt_subspace_eq_of_prime_lem_78]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((matrixSumZmodDef_4 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((matrixSumZmodDef_4 cls a b f).factorization q : ℝ) *
          Real.log (q : ℕ)) (fun f _ => mul_nonneg (Nat.cast_nonneg _) diff_on_diff_exists_lem_8) (Finset.mem_univ _)

private theorem padic_val_log_le_of_sum_lem_2 [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, artinGaloisDef (matrixSumZmodDef_4 cls a b f : ℤ) := by
  have hfin f := (log_prime_eq_lem_4 (matrixSumZmodDef_4 cls a b f)).1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((matrixSumZmodDef_4 cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f,
            ((matrixSumZmodDef_4 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (padic_val_log_le_of_prime_lem_12 hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes,
            ((matrixSumZmodDef_4 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, artinGaloisDef (matrixSumZmodDef_4 cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(log_prime_eq_lem_4 _).2,
            log_abs_eq_lem_2 (prime_lt_lem_10 cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => log_le_lem_1324 _

end h_step_hyp_42816

theorem witt_subspace_le_of_prime_lem_12 {φ : Type} [Fintype φ] (cls : Nat.Primes → φ) {a d : φ → ℤ} {b : ℤ}
    (hb : b ≠ 0) (matrix_det_le_of_cont_lem : ∀ f, a f ≠ 0 ∧ d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
        lam f * B f * d f + mu f * u f = 1 ∧ artinGaloisDef (u f) ≤ artinGaloisDef (a f) ∧ artinGaloisDef (A f) ≤ artinGaloisDef (a f) ∧
        artinGaloisDef (B f) ≤ artinGaloisDef b ∧ artinGaloisDef (lam f) ≤ artinGaloisDef (a f) ∧ artinGaloisDef (mu f) ≤ artinGaloisDef b + artinGaloisDef (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, artinGaloisDef (u f) :=
  ⟨fun f => matrixSumZmodDef_4 cls a b f, wittSubspaceDef_580 cls a b, IsPrimeSuppExistsPred2 cls a b,
    fun f => wittSubspaceDef_508 (IsPrimeSuppExistsPred2 cls a b f * d f) (matrixSumZmodDef_4 cls a b f),
    fun f => IsCoprimeAbsNeZeroPred6 (IsPrimeSuppExistsPred2 cls a b f * d f) (matrixSumZmodDef_4 cls a b f),
    fun f => witt_subspace_prop_of_prime_lem_26 d hb (matrix_det_le_of_cont_lem f).1 (matrix_det_le_of_cont_lem f).2 hd, fun _ _ h => coprime_prop_lem_6 h,
    padic_val_log_le_of_sum_lem_2 hb fun f => (matrix_det_le_of_cont_lem f).1⟩

end ExplicitBounds
