module
public import Proofs.WittSubspace.WittSubspaceNs344WittSubspaceNs12

@[expose] public section

open scoped BigOperators
noncomputable section

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.WittSubspaceNs1006

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

theorem log_le_lem_1324 (x : ℤ) : 0 ≤ artinGaloisDef x := Real.log_nonneg (le_max_left _ _)

theorem log_abs_le_lem_16 {x y : ℤ} (h : |x| ≤ |y|) : artinGaloisDef x ≤ artinGaloisDef y := by
  unfold artinGaloisDef
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem log_abs_le_lem_66 (x y : ℤ) : artinGaloisDef (x * y) ≤ artinGaloisDef x + artinGaloisDef y := by
  unfold artinGaloisDef
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by linarith) (by linarith)]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le h1 h2)
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by linarith))

theorem log_abs_eq_lem_2 {n : ℕ} (hn : 1 ≤ n) : artinGaloisDef (n : ℤ) = Real.log n := by
  unfold artinGaloisDef
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right h]

theorem log_prime_supp_ne_zero_lem {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

theorem log_prime_eq_lem_4 {n : ℕ} (hn : n ≠ 0) :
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

def wittSubspaceDef_508 (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

def IsCoprimeAbsNeZeroPred6 (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

theorem abs_le_of_coprime_lem_6 {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    wittSubspaceDef_508 m n * m + IsCoprimeAbsNeZeroPred6 m n * n = 1 ∧ 0 ≤ wittSubspaceDef_508 m n ∧ wittSubspaceDef_508 m n < n ∧
      |IsCoprimeAbsNeZeroPred6 m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    first
      | exact Int.emod_add_mul_ediv _ _
      | exact Int.val_fld_5274 _ _
      | (rw [Int.emod_def]; ring)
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
  · by_contra hc
    push_neg at hc
    have matrix_linear_le_lem_512 : 0 ≤ (-|m| - 1 - IsCoprimeAbsNeZeroPred6 m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra hc
    push_neg at hc
    have matrix_linear_le_lem_512 : 0 ≤ (IsCoprimeAbsNeZeroPred6 m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

open Classical in
def val_lt_lem_38 : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

def poly_tot_deg_mem_of_mvpoly_lem : ℕ := (val_lt_lem_38 cls a b f).prod (· ^ ·)

def mvpolyPolyMvpolyDef_354 : ℤ := a f / (poly_tot_deg_mem_of_mvpoly_lem cls a b f : ℤ)

def MvpolyPolyStruct6 : ℕ := Int.gcd (mvpolyPolyMvpolyDef_354 cls a b f) b

def coreArithmeticDef_472 : ℤ := mvpolyPolyMvpolyDef_354 cls a b f / (MvpolyPolyStruct6 cls a b f : ℤ)

def mvpolyPolyDerivDef : ℤ := b / (MvpolyPolyStruct6 cls a b f : ℤ)

variable {cls a b f}

theorem prime_eq_of_supp_lem {p : ℕ} (hp : p ∈ (val_lt_lem_38 cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold val_lt_lem_38 at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

theorem witt_subspace_lt_lem_158 : (poly_tot_deg_mem_of_mvpoly_lem cls a b f).factorization = val_lt_lem_38 cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (prime_eq_of_supp_lem hp).1

theorem polynomial_rings_lt_lem_98 : 0 < poly_tot_deg_mem_of_mvpoly_lem cls a b f := by
  unfold poly_tot_deg_mem_of_mvpoly_lem Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (prime_eq_of_supp_lem hp).1.pos _

theorem witt_subspace_eq_of_prime_lem_56 (q : Nat.Primes) :
    val_lt_lem_38 cls a b (cls q) q = (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  unfold val_lt_lem_38
  rw [Finsupp.filter_apply, if_pos ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

theorem coprime_ne_lem_6 (ha : a f ≠ 0) : poly_tot_deg_mem_of_mvpoly_lem cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (polynomial_rings_lt_lem_98 cls a b f).ne' (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [witt_subspace_lt_lem_158, Finsupp.le_def]
  intro p
  unfold val_lt_lem_38
  rw [Finsupp.filter_apply]
  split_ifs
  · rw [Finsupp.tsub_apply]
    exact Nat.sub_le _ _
  · exact Nat.zero_le _

theorem witt_subspace_lt_of_prime_lem_14 {p : ℕ} (hp : p.Prime) (h : p ∣ poly_tot_deg_mem_of_mvpoly_lem cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (poly_tot_deg_mem_of_mvpoly_lem cls a b f).factorization p = (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (polynomial_rings_lt_lem_98 cls a b f).ne' h
  rw [witt_subspace_lt_lem_158] at h1 ⊢
  obtain ⟨_, hc⟩ := prime_eq_of_supp_lem (Finsupp.mem_support_iff.mpr h1.ne')
  unfold val_lt_lem_38 at h1 ⊢
  rw [Finsupp.filter_apply, if_pos ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

theorem spec (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (artin_galois_eq_lem_6832 : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    0 < (poly_tot_deg_mem_of_mvpoly_lem cls a b f : ℤ) ∧
      coreArithmeticDef_472 cls a b f * poly_tot_deg_mem_of_mvpoly_lem cls a b f * b = mvpolyPolyDerivDef cls a b f * a f ∧
      wittSubspaceDef_508 (mvpolyPolyDerivDef cls a b f * d f) (poly_tot_deg_mem_of_mvpoly_lem cls a b f) * mvpolyPolyDerivDef cls a b f * d f +
          IsCoprimeAbsNeZeroPred6 (mvpolyPolyDerivDef cls a b f * d f) (poly_tot_deg_mem_of_mvpoly_lem cls a b f) * poly_tot_deg_mem_of_mvpoly_lem cls a b f = 1 ∧
      artinGaloisDef (poly_tot_deg_mem_of_mvpoly_lem cls a b f) ≤ artinGaloisDef (a f) ∧ artinGaloisDef (coreArithmeticDef_472 cls a b f) ≤ artinGaloisDef (a f) ∧
      artinGaloisDef (mvpolyPolyDerivDef cls a b f) ≤ artinGaloisDef b ∧
      artinGaloisDef (wittSubspaceDef_508 (mvpolyPolyDerivDef cls a b f * d f) (poly_tot_deg_mem_of_mvpoly_lem cls a b f)) ≤ artinGaloisDef (a f) ∧
      artinGaloisDef (IsCoprimeAbsNeZeroPred6 (mvpolyPolyDerivDef cls a b f * d f) (poly_tot_deg_mem_of_mvpoly_lem cls a b f)) ≤ artinGaloisDef b + artinGaloisDef (d f) + 1 := by
  have hu := polynomial_rings_lt_lem_98 cls a b f
  have hu' : (0 : ℤ) < poly_tot_deg_mem_of_mvpoly_lem cls a b f := by exact_mod_cast hu
  have h_dvd_hyp_198 : (poly_tot_deg_mem_of_mvpoly_lem cls a b f : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (coprime_ne_lem_6 ha)
  have h_eq_hyp_4600 : mvpolyPolyMvpolyDef_354 cls a b f * poly_tot_deg_mem_of_mvpoly_lem cls a b f = a f := Int.ediv_mul_cancel h_dvd_hyp_198
  have hg : 0 < MvpolyPolyStruct6 cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hg' : ((MvpolyPolyStruct6 cls a b f : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hA : coreArithmeticDef_472 cls a b f * MvpolyPolyStruct6 cls a b f = mvpolyPolyMvpolyDef_354 cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : mvpolyPolyDerivDef cls a b f * MvpolyPolyStruct6 cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have h_ne_zero_hyp_1268 : mvpolyPolyMvpolyDef_354 cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h_eq_hyp_4600
    exact ha h_eq_hyp_4600.symm
  have hB0 : mvpolyPolyDerivDef cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hB
    exact hb hB.symm
  have heq : coreArithmeticDef_472 cls a b f * poly_tot_deg_mem_of_mvpoly_lem cls a b f * b = mvpolyPolyDerivDef cls a b f * a f := by
    apply mul_right_cancel₀ hg'
    linear_combination ((poly_tot_deg_mem_of_mvpoly_lem cls a b f : ℤ) * b) * hA - a f * hB + b * h_eq_hyp_4600
  have hcop : IsCoprime (mvpolyPolyDerivDef cls a b f * d f) (poly_tot_deg_mem_of_mvpoly_lem cls a b f : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu matrix_linear_eq_lem_7668 => ?_)
    obtain ⟨hc, hlt, core_arithmetic_le_lem_6836⟩ := witt_subspace_lt_of_prime_lem_14 hp hpu
    rw [Int.natAbs_mul] at matrix_linear_eq_lem_7668
    rcases (Nat.Prime.dvd_mul hp).mp matrix_linear_eq_lem_7668 with h_step_hyp_24618 | hpd
    ·
      have e1 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr h_ne_zero_hyp_1268)
        (polynomial_rings_lt_lem_98 cls a b f).ne')
      have e2 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0)
        hg.ne')
      have matrix_linear_eq_lem_9940 := congrArg (fun F => F p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr h_ne_zero_hyp_1268)
        (Int.natAbs_ne_zero.mpr hb))
      have h_eq_hyp_7398 : (mvpolyPolyMvpolyDef_354 cls a b f).natAbs * poly_tot_deg_mem_of_mvpoly_lem cls a b f = (a f).natAbs := by
        rw [← h_eq_hyp_4600, Int.natAbs_mul, Int.natAbs_natCast]
      have h_le_hyp_1628 : (mvpolyPolyDerivDef cls a b f).natAbs * MvpolyPolyStruct6 cls a b f = b.natAbs := by
        have h := congrArg Int.natAbs hB
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
      have hgn : MvpolyPolyStruct6 cls a b f = Nat.gcd (mvpolyPolyMvpolyDef_354 cls a b f).natAbs b.natAbs := rfl
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 matrix_linear_eq_lem_9940
      rw [h_eq_hyp_7398] at e1
      rw [h_le_hyp_1628] at e2
      rw [← hgn] at matrix_linear_eq_lem_9940
      have matrix_linear_eq_lem_662 := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) h_step_hyp_24618
      have matrix_linear_eq_lem_8308 : min ((mvpolyPolyMvpolyDef_354 cls a b f).natAbs.factorization p) (b.natAbs.factorization p) =
          (MvpolyPolyStruct6 cls a b f).factorization p := matrix_linear_eq_lem_9940.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, h_ne_zero_hyp_608, val_fld_1682, h_eq_hyp_9392⟩ := abs_le_of_coprime_lem_6 (mul_ne_zero hB0 artin_galois_eq_lem_6832) hu hcop
  have hua : |(poly_tot_deg_mem_of_mvpoly_lem cls a b f : ℤ)| ≤ |a f| := log_prime_supp_ne_zero_lem h_dvd_hyp_198 ha
  rw [abs_of_pos hu'] at hua
  refine ⟨hu', heq, by linear_combination hbz, log_abs_le_lem_16 (by rw [abs_of_pos hu']; exact hua),
    log_abs_le_lem_16 (log_prime_supp_ne_zero_lem ⟨MvpolyPolyStruct6 cls a b f * poly_tot_deg_mem_of_mvpoly_lem cls a b f, by linear_combination -h_eq_hyp_4600 - (poly_tot_deg_mem_of_mvpoly_lem cls a b f : ℤ) * hA⟩ ha),
    log_abs_le_lem_16 (log_prime_supp_ne_zero_lem ⟨MvpolyPolyStruct6 cls a b f, hB.symm⟩ hb),
    log_abs_le_lem_16 (by rw [abs_of_nonneg h_ne_zero_hyp_608]; linarith), ?_⟩
  calc artinGaloisDef (IsCoprimeAbsNeZeroPred6 (mvpolyPolyDerivDef cls a b f * d f) (poly_tot_deg_mem_of_mvpoly_lem cls a b f))
      ≤ artinGaloisDef (mvpolyPolyDerivDef cls a b f * d f) := log_abs_le_lem_16 h_eq_hyp_9392
    _ ≤ artinGaloisDef (mvpolyPolyDerivDef cls a b f) + artinGaloisDef (d f) := log_abs_le_lem_66 _ _
    _ ≤ artinGaloisDef b + artinGaloisDef (d f) + 1 := by
        have := log_abs_le_lem_16 (log_prime_supp_ne_zero_lem ⟨MvpolyPolyStruct6 cls a b f, hB.symm⟩ hb)
        linarith

theorem supp_tot_deg_le_of_mvpoly_poly_lem_4 [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((poly_tot_deg_mem_of_mvpoly_lem cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  haveI := Fact.mk q.prop
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have core_arithmetic_eq_lem_15176 : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb), padicValRat.of_int,
      padicValRat.of_int, Nat.factorization_def _ q.prop, Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [core_arithmetic_eq_lem_15176]; push_cast; ring
    _ ≤ ((poly_tot_deg_mem_of_mvpoly_lem cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        apply mul_le_mul_of_nonneg_right _ diff_on_diff_exists_lem_8
        rw [witt_subspace_lt_lem_158, witt_subspace_eq_of_prime_lem_56]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((poly_tot_deg_mem_of_mvpoly_lem cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((poly_tot_deg_mem_of_mvpoly_lem cls a b f).factorization q : ℝ) * Real.log (q : ℕ))
          (fun f _ => mul_nonneg (Nat.cast_nonneg _) diff_on_diff_exists_lem_8) (Finset.mem_univ _)

theorem padic_val_log_le_of_sum_lem [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, artinGaloisDef (poly_tot_deg_mem_of_mvpoly_lem cls a b f : ℤ) := by
  have hfin : ∀ f, (Function.support fun q : Nat.Primes =>
      ((poly_tot_deg_mem_of_mvpoly_lem cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite :=
    fun f => (log_prime_eq_lem_4 (polynomial_rings_lt_lem_98 cls a b f).ne').1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((poly_tot_deg_mem_of_mvpoly_lem cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f, ((poly_tot_deg_mem_of_mvpoly_lem cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (supp_tot_deg_le_of_mvpoly_poly_lem_4 hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes, ((poly_tot_deg_mem_of_mvpoly_lem cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, artinGaloisDef (poly_tot_deg_mem_of_mvpoly_lem cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(log_prime_eq_lem_4 (polynomial_rings_lt_lem_98 cls a b f).ne').2, log_abs_eq_lem_2 (polynomial_rings_lt_lem_98 cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => log_le_lem_1324 _

theorem coprime_prop_lem_20 {f f' : φ} (h : f ≠ f') :
    IsCoprime (poly_tot_deg_mem_of_mvpoly_lem cls a b f : ℤ) (poly_tot_deg_mem_of_mvpoly_lem cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun p hp h1 h2 =>
    h ((witt_subspace_lt_of_prime_lem_14 hp h1).1.symm.trans (witt_subspace_lt_of_prime_lem_14 hp h2).1))

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.WittSubspaceNs1006

open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.WittSubspaceNs1006 in
theorem Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.core_arithmetic_eq_lem_304 : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.CoreArithmeticNs2976 := by
  intro φ _ cls a d b hb matrix_det_le_of_cont_lem hd
  refine ⟨fun f => (poly_tot_deg_mem_of_mvpoly_lem cls a b f : ℤ), coreArithmeticDef_472 cls a b, mvpolyPolyDerivDef cls a b,
    fun f => wittSubspaceDef_508 (mvpolyPolyDerivDef cls a b f * d f) (poly_tot_deg_mem_of_mvpoly_lem cls a b f),
    fun f => IsCoprimeAbsNeZeroPred6 (mvpolyPolyDerivDef cls a b f * d f) (poly_tot_deg_mem_of_mvpoly_lem cls a b f),
    fun f => spec d hb (matrix_det_le_of_cont_lem f).1 (matrix_det_le_of_cont_lem f).2 hd, fun f f' h => coprime_prop_lem_20 h,
    padic_val_log_le_of_sum_lem hb fun f => (matrix_det_le_of_cont_lem f).1⟩
