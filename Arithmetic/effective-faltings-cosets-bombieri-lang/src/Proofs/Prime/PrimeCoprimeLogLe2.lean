module
public import Proofs.WittVector.WittMvpolyMatrix12

@[expose] public section

open scoped BigOperators
noncomputable section

namespace aux_sym_5167.aux_sym_10678.AuxNs2143.PrimeCoprimeNs

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

theorem aux_le_lem_8631 (x : ℤ) : 0 ≤ aux_sym_17 x := Real.log_nonneg (le_max_left _ _)

theorem aux_le_lem_1073 {x y : ℤ} (h : |x| ≤ |y|) : aux_sym_17 x ≤ aux_sym_17 y := by
  unfold aux_sym_17
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem aux_le_lem_3195 (x y : ℤ) : aux_sym_17 (x * y) ≤ aux_sym_17 x + aux_sym_17 y := by
  unfold aux_sym_17
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by linarith) (by linarith)]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le h1 h2)
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by linarith))

theorem log_eq_lem_24 {n : ℕ} (hn : 1 ≤ n) : aux_sym_17 (n : ℤ) = Real.log n := by
  unfold aux_sym_17
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right h]

theorem aux_le_lem_1117 {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

theorem log_sum_eq_lem_18 {n : ℕ} (hn : n ≠ 0) :
    (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ)).Finite ∧
      ∑ᶠ q : Nat.Primes, (n.factorization q : ℝ) * Real.log (q : ℕ) = Real.log n := by
  have hs : (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ)) ⊆
      ↑(n.primeFactors.preimage (fun q : Nat.Primes => (q : ℕ)) (Function.Injective.injOn (f := fun q : Nat.Primes => (q : ℕ)) fun _ _ h => Subtype.ext h)) := by
    intro q hq
    rw [Finset.mem_coe]
    refine Finset.mem_preimage.mpr ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    apply hq
    simp [h0]
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine (Finset.sum_preimage (fun q : Nat.Primes => (q : ℕ)) n.primeFactors _
    (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    fun p hp hr => (hr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩).elim).trans ?_
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

def aux_sym_5131 (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

def aux_sym_6079 (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

theorem aux_le_lem_7563 {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    aux_sym_5131 m n * m + aux_sym_6079 m n * n = 1 ∧ 0 ≤ aux_sym_5131 m n ∧ aux_sym_5131 m n < n ∧
      |aux_sym_6079 m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    first
      | exact Int.emod_add_mul_ediv _ _
      | exact Int.h_step_43208 _ _
      | (rw [Int.emod_def]; ring)
  have h_step_17229 : 0 ≤ aux_sym_5131 m n := Int.emod_nonneg _ hn'.ne'
  have aux_sym_2961 : aux_sym_5131 m n < n := Int.emod_lt_of_pos _ hn'
  have hsum : aux_sym_5131 m n * m + aux_sym_6079 m n * n = 1 := by
    unfold aux_sym_5131 aux_sym_6079
    linear_combination m * h2 - h1
  refine ⟨hsum, h_step_17229, aux_sym_2961, ?_⟩
  have hM : 1 ≤ |m| := Int.one_le_abs hm
  have hm1 := le_abs_self m
  have aux_sym_3668 := neg_abs_le m
  have p1 : 0 ≤ aux_sym_5131 m n * (|m| + m) := mul_nonneg h_step_17229 (by linarith)
  have p2 : 0 ≤ aux_sym_5131 m n * (|m| - m) := mul_nonneg h_step_17229 (by linarith)
  have aux_sym_838 : 0 ≤ ((n : ℤ) - 1 - aux_sym_5131 m n) * |m| := mul_nonneg (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · by_contra hc
    push_neg at hc
    have aux_sym_2364 : 0 ≤ (-|m| - 1 - aux_sym_6079 m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra hc
    push_neg at hc
    have aux_sym_2364 : 0 ≤ (aux_sym_6079 m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

open Classical in
def aux_decl_527 : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

def aux_decl_365 : ℕ := (aux_decl_527 cls a b f).prod (· ^ ·)

def aux_sym_9082 : ℤ := a f / (aux_decl_365 cls a b f : ℤ)

def aux_decl_428 : ℕ := Int.gcd (aux_sym_9082 cls a b f) b

def aux_sym_1845 : ℤ := aux_sym_9082 cls a b f / (aux_decl_428 cls a b f : ℤ)

def aux_decl_84 : ℤ := b / (aux_decl_428 cls a b f : ℤ)

variable {cls a b f}

theorem prime_eq_lem_3 {p : ℕ} (hp : p ∈ (aux_decl_527 cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold aux_decl_527 at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

theorem aux_eq_lem_13718 : (aux_decl_365 cls a b f).factorization = aux_decl_527 cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (prime_eq_lem_3 hp).1

theorem aux_lt_lem_496 : 0 < aux_decl_365 cls a b f := by
  unfold aux_decl_365 Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (prime_eq_lem_3 hp).1.pos _

theorem aux_eq_lem_7360 (q : Nat.Primes) :
    aux_decl_527 cls a b (cls q) q = (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  unfold aux_decl_527
  rw [Finsupp.filter_apply, if_pos ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

theorem aux_lem_24479 (ha : a f ≠ 0) : aux_decl_365 cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (aux_lt_lem_496 cls a b f).ne' (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [aux_eq_lem_13718, Finsupp.le_def]
  intro p
  unfold aux_decl_527
  rw [Finsupp.filter_apply]
  split_ifs
  · rw [Finsupp.tsub_apply]
    exact Nat.sub_le _ _
  · exact Nat.zero_le _

theorem lt_of_prime_lem_28 {p : ℕ} (hp : p.Prime) (h : p ∣ aux_decl_365 cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (aux_decl_365 cls a b f).factorization p = (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (aux_lt_lem_496 cls a b f).ne' h
  rw [aux_eq_lem_13718] at h1 ⊢
  obtain ⟨_, hc⟩ := prime_eq_lem_3 (Finsupp.mem_support_iff.mpr h1.ne')
  unfold aux_decl_527 at h1 ⊢
  rw [Finsupp.filter_apply, if_pos ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

theorem spec (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (aux_sym_7270 : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    0 < (aux_decl_365 cls a b f : ℤ) ∧
      aux_sym_1845 cls a b f * aux_decl_365 cls a b f * b = aux_decl_84 cls a b f * a f ∧
      aux_sym_5131 (aux_decl_84 cls a b f * d f) (aux_decl_365 cls a b f) * aux_decl_84 cls a b f * d f +
          aux_sym_6079 (aux_decl_84 cls a b f * d f) (aux_decl_365 cls a b f) * aux_decl_365 cls a b f = 1 ∧
      aux_sym_17 (aux_decl_365 cls a b f) ≤ aux_sym_17 (a f) ∧ aux_sym_17 (aux_sym_1845 cls a b f) ≤ aux_sym_17 (a f) ∧
      aux_sym_17 (aux_decl_84 cls a b f) ≤ aux_sym_17 b ∧
      aux_sym_17 (aux_sym_5131 (aux_decl_84 cls a b f * d f) (aux_decl_365 cls a b f)) ≤ aux_sym_17 (a f) ∧
      aux_sym_17 (aux_sym_6079 (aux_decl_84 cls a b f * d f) (aux_decl_365 cls a b f)) ≤ aux_sym_17 b + aux_sym_17 (d f) + 1 := by
  have hu := aux_lt_lem_496 cls a b f
  have hu' : (0 : ℤ) < aux_decl_365 cls a b f := by exact_mod_cast hu
  have h_step_42181 : (aux_decl_365 cls a b f : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (aux_lem_24479 ha)
  have h_step_26664 : aux_sym_9082 cls a b f * aux_decl_365 cls a b f = a f := Int.ediv_mul_cancel h_step_42181
  have hg : 0 < aux_decl_428 cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hg' : ((aux_decl_428 cls a b f : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hA : aux_sym_1845 cls a b f * aux_decl_428 cls a b f = aux_sym_9082 cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : aux_decl_84 cls a b f * aux_decl_428 cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have h_step_35388 : aux_sym_9082 cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h_step_26664
    exact ha h_step_26664.symm
  have hB0 : aux_decl_84 cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hB
    exact hb hB.symm
  have heq : aux_sym_1845 cls a b f * aux_decl_365 cls a b f * b = aux_decl_84 cls a b f * a f := by
    apply mul_right_cancel₀ hg'
    linear_combination ((aux_decl_365 cls a b f : ℤ) * b) * hA - a f * hB + b * h_step_26664
  have hcop : IsCoprime (aux_decl_84 cls a b f * d f) (aux_decl_365 cls a b f : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu aux_sym_6094 => ?_)
    obtain ⟨hc, hlt, aux_sym_11019⟩ := lt_of_prime_lem_28 hp hpu
    rw [Int.natAbs_mul] at aux_sym_6094
    rcases (Nat.Prime.dvd_mul hp).mp aux_sym_6094 with h_step_21788 | hpd
    ·
      have e1 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr h_step_35388)
        (aux_lt_lem_496 cls a b f).ne')
      have e2 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0)
        hg.ne')
      have aux_sym_7858 := congrArg (fun F => F p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr h_step_35388)
        (Int.natAbs_ne_zero.mpr hb))
      have h_step_42358 : (aux_sym_9082 cls a b f).natAbs * aux_decl_365 cls a b f = (a f).natAbs := by
        rw [← h_step_26664, Int.natAbs_mul, Int.natAbs_natCast]
      have h_step_6099 : (aux_decl_84 cls a b f).natAbs * aux_decl_428 cls a b f = b.natAbs := by
        have h := congrArg Int.natAbs hB
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
      have hgn : aux_decl_428 cls a b f = Nat.gcd (aux_sym_9082 cls a b f).natAbs b.natAbs := rfl
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 aux_sym_7858
      rw [h_step_42358] at e1
      rw [h_step_6099] at e2
      rw [← hgn] at aux_sym_7858
      have aux_sym_755 := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) h_step_21788
      have aux_sym_6595 : min ((aux_sym_9082 cls a b f).natAbs.factorization p) (b.natAbs.factorization p) =
          (aux_decl_428 cls a b f).factorization p := aux_sym_7858.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, h_step_17229, aux_sym_2961, h_step_53620⟩ := aux_le_lem_7563 (mul_ne_zero hB0 aux_sym_7270) hu hcop
  have hua : |(aux_decl_365 cls a b f : ℤ)| ≤ |a f| := aux_le_lem_1117 h_step_42181 ha
  rw [abs_of_pos hu'] at hua
  refine ⟨hu', heq, by linear_combination hbz, aux_le_lem_1073 (by rw [abs_of_pos hu']; exact hua),
    aux_le_lem_1073 (aux_le_lem_1117 ⟨aux_decl_428 cls a b f * aux_decl_365 cls a b f, by linear_combination -h_step_26664 - (aux_decl_365 cls a b f : ℤ) * hA⟩ ha),
    aux_le_lem_1073 (aux_le_lem_1117 ⟨aux_decl_428 cls a b f, hB.symm⟩ hb),
    aux_le_lem_1073 (by rw [abs_of_nonneg h_step_17229]; linarith), ?_⟩
  calc aux_sym_17 (aux_sym_6079 (aux_decl_84 cls a b f * d f) (aux_decl_365 cls a b f))
      ≤ aux_sym_17 (aux_decl_84 cls a b f * d f) := aux_le_lem_1073 h_step_53620
    _ ≤ aux_sym_17 (aux_decl_84 cls a b f) + aux_sym_17 (d f) := aux_le_lem_3195 _ _
    _ ≤ aux_sym_17 b + aux_sym_17 (d f) + 1 := by
        have := aux_le_lem_1073 (aux_le_lem_1117 ⟨aux_decl_428 cls a b f, hB.symm⟩ hb)
        linarith

theorem aux_sym_5917 [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((aux_decl_365 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  haveI := Fact.mk q.prop
  have aux_sym_5417 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have aux_sym_6589 : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb), padicValRat.of_int,
      padicValRat.of_int, Nat.factorization_def _ q.prop, Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [aux_sym_6589]; push_cast; ring
    _ ≤ ((aux_decl_365 cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        apply mul_le_mul_of_nonneg_right _ aux_sym_5417
        rw [aux_eq_lem_13718, aux_eq_lem_7360]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((aux_decl_365 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((aux_decl_365 cls a b f).factorization q : ℝ) * Real.log (q : ℕ))
          (fun f _ => mul_nonneg (Nat.cast_nonneg _) aux_sym_5417) (Finset.mem_univ _)

theorem log_sum_le_lem_13 [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, aux_sym_17 (aux_decl_365 cls a b f : ℤ) := by
  have hfin : ∀ f, (Function.support fun q : Nat.Primes =>
      ((aux_decl_365 cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite :=
    fun f => (log_sum_eq_lem_18 (aux_lt_lem_496 cls a b f).ne').1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((aux_decl_365 cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f, ((aux_decl_365 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (aux_sym_5917 hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes, ((aux_decl_365 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, aux_sym_17 (aux_decl_365 cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(log_sum_eq_lem_18 (aux_lt_lem_496 cls a b f).ne').2, log_eq_lem_24 (aux_lt_lem_496 cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => aux_le_lem_8631 _

theorem aux_lem_13212 {f f' : φ} (h : f ≠ f') :
    IsCoprime (aux_decl_365 cls a b f : ℤ) (aux_decl_365 cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun p hp h1 h2 =>
    h ((lt_of_prime_lem_28 hp h1).1.symm.trans (lt_of_prime_lem_28 hp h2).1))

end aux_sym_5167.aux_sym_10678.AuxNs2143.PrimeCoprimeNs

open aux_sym_5167.aux_sym_10678.AuxNs2143.PrimeCoprimeNs in
theorem aux_sym_5167.aux_sym_10678.AuxNs2143.aux_decl_453 : aux_sym_5167.aux_sym_10678.AuxNs2143.AuxNs5072 := by
  intro φ _ cls a d b hb aux_sym_5150 hd
  refine ⟨fun f => (aux_decl_365 cls a b f : ℤ), aux_sym_1845 cls a b, aux_decl_84 cls a b,
    fun f => aux_sym_5131 (aux_decl_84 cls a b f * d f) (aux_decl_365 cls a b f),
    fun f => aux_sym_6079 (aux_decl_84 cls a b f * d f) (aux_decl_365 cls a b f),
    fun f => spec d hb (aux_sym_5150 f).1 (aux_sym_5150 f).2 hd, fun f f' h => aux_lem_13212 h,
    log_sum_le_lem_13 hb fun f => (aux_sym_5150 f).1⟩
