import Proofs.WittVector.WittNumberFieldMvpoly52

namespace aux_sym_4781

open aux_sym_5167 (aux_sym_17)

private theorem aux_le_lem_8631 (x : ℤ) : 0 ≤ aux_sym_17 x := Real.log_nonneg (le_max_left _ _)

private theorem aux_le_lem_1073 {x y : ℤ} (h : |x| ≤ |y|) : aux_sym_17 x ≤ aux_sym_17 y := by
  unfold aux_sym_5167.aux_sym_17
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast h))

private theorem aux_le_lem_3195 (x y : ℤ) : aux_sym_17 (x * y) ≤ aux_sym_17 x + aux_sym_17 y := by
  unfold aux_sym_5167.aux_sym_17
  rw [← Real.log_mul (by positivity) (by positivity)]
  gcongr
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem log_eq_lem_24 {n : ℕ} (hn : 1 ≤ n) : aux_sym_17 (n : ℤ) = Real.log n := by
  unfold aux_sym_5167.aux_sym_17
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hn)]

private theorem aux_le_lem_1117 {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

private theorem aux_le_lem_4785 {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : aux_sym_17 x ≤ aux_sym_17 y :=
  aux_le_lem_1073 (aux_le_lem_1117 h hy)

private theorem log_sum_eq_lem_18 (n : ℕ) :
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

private def aux_sym_5131 (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

private def aux_sym_6079 (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

private theorem aux_le_lem_7563 {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    aux_sym_5131 m n * m + aux_sym_6079 m n * n = 1 ∧ 0 ≤ aux_sym_5131 m n ∧
      aux_sym_5131 m n < n ∧ |aux_sym_6079 m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    rw [Int.emod_def]
    ring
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
  · by_contra! hc
    have aux_sym_2364 : 0 ≤ (-|m| - 1 - aux_sym_6079 m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra! hc
    have aux_sym_2364 : 0 ≤ (aux_sym_6079 m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

section h_step_37810

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

open Classical in
private noncomputable def primeDef_174 : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter
    fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

private noncomputable def auxDef_10545 : ℕ := (primeDef_174 cls a b f).prod (· ^ ·)

private noncomputable def auxDef_8852 : ℤ := a f / (auxDef_10545 cls a b f : ℤ)

private noncomputable def auxDef_14235 : ℕ := Int.gcd (auxDef_8852 cls a b f) b

private noncomputable def auxDef_7629 : ℤ := auxDef_8852 cls a b f / (auxDef_14235 cls a b f : ℤ)

private noncomputable def auxDef_8772 : ℤ := b / (auxDef_14235 cls a b f : ℤ)

variable {cls a b f}

private theorem prime_eq_lem_3 {p : ℕ} (hp : p ∈ (primeDef_174 cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold primeDef_174 at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

private theorem aux_eq_lem_2817 :
    (auxDef_10545 cls a b f).factorization = primeDef_174 cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (prime_eq_lem_3 hp).1

private theorem aux_lt_lem_513 : 0 < auxDef_10545 cls a b f := by
  unfold auxDef_10545 Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (prime_eq_lem_3 hp).1.pos _

private theorem aux_lem_18751 (q : Nat.Primes) :
    primeDef_174 cls a b (cls q) q =
      (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  classical
  unfold primeDef_174
  rw [Finsupp.filter_apply_pos _ _ ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

private theorem aux_lem_27595 (ha : a f ≠ 0) : auxDef_10545 cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (aux_lt_lem_513 cls a b f).ne'
    (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [aux_eq_lem_2817, Finsupp.le_def]
  intro p
  unfold primeDef_174
  rw [Finsupp.filter_apply]
  split_ifs
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

private theorem lt_of_prime_lem_26 {p : ℕ} (hp : p.Prime) (h : p ∣ auxDef_10545 cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (auxDef_10545 cls a b f).factorization p =
        (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (aux_lt_lem_513 cls a b f).ne' h
  rw [aux_eq_lem_2817] at h1 ⊢
  obtain ⟨_, hc⟩ := prime_eq_lem_3 (Finsupp.mem_support_iff.mpr h1.ne')
  classical
  unfold primeDef_174 at h1 ⊢
  rw [Finsupp.filter_apply_pos _ _ ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

private theorem aux_lem_7974 {f f' : φ} (h : f ≠ f') :
    IsCoprime (auxDef_10545 cls a b f : ℤ) (auxDef_10545 cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun _ hp h1 h2 =>
    h ((lt_of_prime_lem_26 hp h1).1.symm.trans (lt_of_prime_lem_26 hp h2).1))

private theorem aux_lem_8629 (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (aux_sym_7270 : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    let u := auxDef_10545 cls a b f
    let B := auxDef_8772 cls a b f
    0 < (u : ℤ) ∧ auxDef_7629 cls a b f * u * b = B * a f ∧
      aux_sym_5131 (B * d f) u * B * d f + aux_sym_6079 (B * d f) u * u = 1 ∧
      aux_sym_17 u ≤ aux_sym_17 (a f) ∧ aux_sym_17 (auxDef_7629 cls a b f) ≤ aux_sym_17 (a f) ∧ aux_sym_17 B ≤ aux_sym_17 b ∧
      aux_sym_17 (aux_sym_5131 (B * d f) u) ≤ aux_sym_17 (a f) ∧
      aux_sym_17 (aux_sym_6079 (B * d f) u) ≤ aux_sym_17 b + aux_sym_17 (d f) + 1 := by
  intro u B
  have hu : 0 < u := aux_lt_lem_513 cls a b f
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hua : (u : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (aux_lem_27595 ha)
  have h_step_26664 : auxDef_8852 cls a b f * u = a f := Int.ediv_mul_cancel hua
  have hg : 0 < auxDef_14235 cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hA : auxDef_7629 cls a b f * auxDef_14235 cls a b f = auxDef_8852 cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : B * auxDef_14235 cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have h_step_35388 : auxDef_8852 cls a b f ≠ 0 := by
    rintro h0
    exact ha (by rw [← h_step_26664, h0, zero_mul])
  have hB0 : B ≠ 0 := by
    rintro h0
    exact hb (by rw [← hB, h0, zero_mul])
  have h_step_16121 : B ∣ b := ⟨_, hB.symm⟩
  have hcop : IsCoprime (B * d f) (u : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu aux_sym_6094 => ?_)
    obtain ⟨hc, hlt, aux_sym_11019⟩ := lt_of_prime_lem_26 hp hpu
    change u.factorization p = _ at aux_sym_11019
    rw [Int.natAbs_mul] at aux_sym_6094
    rcases (Nat.Prime.dvd_mul hp).mp aux_sym_6094 with h_step_21788 | hpd
    · have e1 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr h_step_35388) hu.ne')
      have e2 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0) hg.ne')
      have aux_sym_7858 := congrArg (· p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr h_step_35388)
        (Int.natAbs_ne_zero.mpr hb))
      have h_step_42358 : (auxDef_8852 cls a b f).natAbs * u = (a f).natAbs := by
        rw [← h_step_26664, Int.natAbs_mul, Int.natAbs_natCast]
      have h_step_6099 : B.natAbs * auxDef_14235 cls a b f = b.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hB
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 aux_sym_7858
      rw [h_step_42358] at e1
      rw [h_step_6099] at e2
      have aux_sym_755 := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) h_step_21788
      have aux_sym_6595 : min ((auxDef_8852 cls a b f).natAbs.factorization p)
          (b.natAbs.factorization p) = (auxDef_14235 cls a b f).factorization p := aux_sym_7858.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, h_step_17229, aux_sym_2961, h_step_53620⟩ := aux_le_lem_7563 (mul_ne_zero hB0 aux_sym_7270) hu hcop
  have h_step_6109 : (u : ℤ) ≤ |a f| := (abs_of_pos hu').symm ▸ aux_le_lem_1117 hua ha
  refine ⟨hu', ?_, by linear_combination hbz, aux_le_lem_4785 hua ha,
    aux_le_lem_4785 ⟨auxDef_14235 cls a b f * u, by linear_combination -h_step_26664 - (u : ℤ) * hA⟩ ha,
    aux_le_lem_4785 h_step_16121 hb, aux_le_lem_1073 (by rw [abs_of_nonneg h_step_17229]; linarith), ?_⟩
  · apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hg.ne')
    linear_combination ((u : ℤ) * b) * hA - a f * hB + b * h_step_26664
  · calc aux_sym_17 (aux_sym_6079 (B * d f) u) ≤ aux_sym_17 (B * d f) := aux_le_lem_1073 h_step_53620
      _ ≤ aux_sym_17 B + aux_sym_17 (d f) := aux_le_lem_3195 _ _
      _ ≤ aux_sym_17 b + aux_sym_17 (d f) + 1 := by linarith [aux_le_lem_4785 h_step_16121 hb]

private theorem log_sum_le_lem_74 [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0)
    (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((auxDef_10545 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  have := Fact.mk q.prop
  have aux_sym_5417 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have aux_sym_6589 : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb),
      padicValRat.of_int, padicValRat.of_int, Nat.factorization_def _ q.prop,
      Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [aux_sym_6589]; push_cast; ring
    _ ≤ ((auxDef_10545 cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        gcongr
        rw [aux_eq_lem_2817, aux_lem_18751]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((auxDef_10545 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((auxDef_10545 cls a b f).factorization q : ℝ) *
          Real.log (q : ℕ)) (fun f _ => mul_nonneg (Nat.cast_nonneg _) aux_sym_5417) (Finset.mem_univ _)

private theorem log_sum_le_lem_28 [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, aux_sym_17 (auxDef_10545 cls a b f : ℤ) := by
  have hfin f := (log_sum_eq_lem_18 (auxDef_10545 cls a b f)).1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((auxDef_10545 cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f,
            ((auxDef_10545 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (log_sum_le_lem_74 hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes,
            ((auxDef_10545 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, aux_sym_17 (auxDef_10545 cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(log_sum_eq_lem_18 _).2,
            log_eq_lem_24 (aux_lt_lem_513 cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => aux_le_lem_8631 _

end h_step_37810

theorem log_sum_le_lem_17 {φ : Type} [Fintype φ] (cls : Nat.Primes → φ) {a d : φ → ℤ} {b : ℤ}
    (hb : b ≠ 0) (aux_sym_5150 : ∀ f, a f ≠ 0 ∧ d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
        lam f * B f * d f + mu f * u f = 1 ∧ aux_sym_17 (u f) ≤ aux_sym_17 (a f) ∧ aux_sym_17 (A f) ≤ aux_sym_17 (a f) ∧
        aux_sym_17 (B f) ≤ aux_sym_17 b ∧ aux_sym_17 (lam f) ≤ aux_sym_17 (a f) ∧ aux_sym_17 (mu f) ≤ aux_sym_17 b + aux_sym_17 (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, aux_sym_17 (u f) :=
  ⟨fun f => auxDef_10545 cls a b f, auxDef_7629 cls a b, auxDef_8772 cls a b,
    fun f => aux_sym_5131 (auxDef_8772 cls a b f * d f) (auxDef_10545 cls a b f),
    fun f => aux_sym_6079 (auxDef_8772 cls a b f * d f) (auxDef_10545 cls a b f),
    fun f => aux_lem_8629 d hb (aux_sym_5150 f).1 (aux_sym_5150 f).2 hd, fun _ _ h => aux_lem_7974 h,
    log_sum_le_lem_28 hb fun f => (aux_sym_5150 f).1⟩

end aux_sym_4781
