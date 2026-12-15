module

public import Proofs.ZetaLSeries.AnalyticZeroFreeIdealTendstoCard
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

@[expose] public section

namespace AnalyticZeroFree

open Filter Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

theorem ideal_eq_lem_130 : Countable (𝓞 K) :=
  (Module.Free.chooseBasis ℤ (𝓞 K)).equivFun.toEquiv.injective.countable

theorem ideal_eq_lem_250 : Countable (Ideal (𝓞 K)) := by
  have := ideal_eq_lem_130 K
  refine Function.Surjective.countable
    (f := fun s : Finset (𝓞 K) ↦ Ideal.span (s : Set (𝓞 K))) fun I ↦ ?_
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  exact ⟨s, hs⟩

noncomputable def idealInjDef : Ideal (𝓞 K) → ℕ :=
  (@exists_injective_nat _ (ideal_eq_lem_250 K)).choose

theorem ideal_inj_eq_lem : Function.Injective (idealInjDef K) :=
  (@exists_injective_nat _ (ideal_eq_lem_250 K)).choose_spec

noncomputable def primeInjIdealDef (I : Ideal (𝓞 K)) : ℕ :=
  Nat.nth Nat.Prime (idealInjDef K I)

theorem ideal_prime_inj_eq_lem : Function.Injective (primeInjIdealDef K) :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp (ideal_inj_eq_lem K)

theorem ideal_prime_eq_lem_40 (I : Ideal (𝓞 K)) : (primeInjIdealDef K I).Prime :=
  Nat.prime_nth_prime _

noncomputable def idealIdealDef_6 (I : Ideal (𝓞 K)) : ℕ :=
  ((normalizedFactors I).map (primeInjIdealDef K)).prod

omit [NumberField K] in
theorem ideal_ne_zero_lem_4 {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : I ≠ 0 := by
  rwa [Ideal.zero_eq_bot]

theorem zeta_lseries_eq_of_ideal_lem_8 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (matrix_eq_zero_lem_168 : J ≠ ⊥) :
    idealIdealDef_6 K (I * J) = idealIdealDef_6 K I * idealIdealDef_6 K J := by
  simp [idealIdealDef_6, normalizedFactors_mul (ideal_ne_zero_lem_4 K hI) (ideal_ne_zero_lem_4 K matrix_eq_zero_lem_168)]

theorem zeta_lseries_eq_of_ideal_prime_lem_2 {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    idealIdealDef_6 K P = primeInjIdealDef K P := by
  simp [idealIdealDef_6, normalizedFactors_irreducible (Ideal.prime_of_isPrime h0 hP).irreducible]

theorem ideal_eq_lem_448 : idealIdealDef_6 K ⊤ = 1 := by
  simp [idealIdealDef_6, ← Ideal.one_eq_top, normalizedFactors_one]

theorem zeta_lseries_eq_of_ideal_lem_2 (I : Ideal (𝓞 K)) :
    normalizedFactors (idealIdealDef_6 K I) = (normalizedFactors I).map (primeInjIdealDef K) :=
  normalizedFactors_prod_of_prime fun p hp ↦ by
    obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 hp
    exact (ideal_prime_eq_lem_40 K P).prime

theorem ideal_inj_ne_lem : Function.Injective
    (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ idealIdealDef_6 K I.1) := by
  intro I J h
  have h1 := congrArg normalizedFactors h
  simp only [zeta_lseries_eq_of_ideal_lem_2] at h1
  have h2 := Multiset.map_injective (ideal_prime_inj_eq_lem K) h1
  refine Subtype.ext ?_
  rw [← associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_zero_lem_4 K I.2)),
    ← associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_zero_lem_4 K J.2)), h2]

open scoped Classical in
noncomputable def IsIdealPrimeExistsPred28 (w : ℂ) (p : ℕ) : ℂ :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, primeInjIdealDef K P.1 = p then
    (absNorm h.choose.1 : ℂ) ^ (-w)
  else 0

theorem zeta_lseries_eq_of_ideal_prime_lem (w : ℂ) (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    IsIdealPrimeExistsPred28 K w (primeInjIdealDef K P.1) = (absNorm P.1 : ℂ) ^ (-w) := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, primeInjIdealDef K Q.1 = primeInjIdealDef K P.1 :=
    ⟨P, rfl⟩
  rw [IsIdealPrimeExistsPred28, dite_eq_left_of_eq_true (eq_true h), ideal_prime_inj_eq_lem K h.choose_spec]

theorem ideal_prime_ne_lem_10 {w : ℂ} {p : ℕ} (h : IsIdealPrimeExistsPred28 K w p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, primeInjIdealDef K P.1 = p := by
  by_contra hn
  exact h (by rw [IsIdealPrimeExistsPred28, dite_eq_right_of_eq_false (eq_false hn)])

noncomputable def zetaLseriesDef_6 (w : ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ IsIdealPrimeExistsPred28 K w p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem zeta_lseries_eq_of_prime_lem (w : ℂ) {p : ℕ} (hp : p.Prime) :
    zetaLseriesDef_6 K w p = IsIdealPrimeExistsPred28 K w p := by
  simp [zetaLseriesDef_6, hp.ne_zero, hp.factorization]

noncomputable def prime_lt_lem_12 (w : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := (absNorm I : ℂ) ^ (-w)
  map_one' := by simp
  map_mul' I J := by simp [map_mul, Complex.natCast_mul_natCast_cpow]

theorem zeta_lseries_eq_of_ideal_lem (w : ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    zetaLseriesDef_6 K w (idealIdealDef_6 K I) = (absNorm I : ℂ) ^ (-w) := by
  have h1 : (absNorm I : ℂ) ^ (-w) = prime_lt_lem_12 K w I := rfl
  conv_rhs => rw [h1, ← associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_zero_lem_4 K hI))]
  rw [idealIdealDef_6, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [zeta_lseries_eq_of_prime_lem K w (ideal_prime_eq_lem_40 K P),
    zeta_lseries_eq_of_ideal_prime_lem K w ⟨P, Ideal.isPrime_of_prime hp, h0⟩]
  rfl

theorem ideal_ne_lem_14 (w : ℂ) (n : ℕ) (hn : zetaLseriesDef_6 K w n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, idealIdealDef_6 K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, ideal_eq_lem_448 K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := ideal_prime_ne_lem_10 K (zeta_lseries_eq_of_prime_lem K w hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (zeta_lseries_eq_of_ideal_prime_lem_2 K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases Ideal.mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [zeta_lseries_eq_of_ideal_lem_8 K I.2 J.2, hI, matrix_eq_zero_lem_168]

theorem zeta_lseries_eq_zero_of_ideal_lem_2 (w : ℂ) (n : ℕ)
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ idealIdealDef_6 K I.1) :
    zetaLseriesDef_6 K w n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := ideal_ne_lem_14 K w n h
  exact hn ⟨I, hI⟩

theorem norm_prop_lem_2 {w : ℂ} (hw : 1 < w.re) :
    Summable fun n ↦ ‖zetaLseriesDef_6 K w n‖ := by
  rw [← (ideal_inj_ne_lem K).summable_iff fun n hn ↦ by
    rw [zeta_lseries_eq_zero_of_ideal_lem_2 K w n hn, norm_zero]]
  refine (prime_spectrum_ideal_norm_ideal_eq_lem_10 K hw).congr fun I ↦ ?_
  simp only [Function.comp_apply, zeta_lseries_eq_of_ideal_lem K w I.2]
  rw [Complex.norm_natCast_cpow_of_pos (ideal_norm_ideal_lt_lem_4 K I), Complex.neg_re]

theorem ideal_ne_of_sum_lem (w : ℂ) :
    ∑' n, zetaLseriesDef_6 K w n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) := by
  rw [← (ideal_inj_ne_lem K).tsum_eq (f := fun n ↦ zetaLseriesDef_6 K w n) fun n hn ↦ by
    by_contra h
    exact hn (zeta_lseries_eq_zero_of_ideal_lem_2 K w n h)]
  exact tsum_congr fun I ↦ zeta_lseries_eq_of_ideal_lem K w I.2

theorem ideal_prime_ne_of_sum_lem (w : ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - zetaLseriesDef_6 K w p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
        -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w)) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨primeInjIdealDef K P.1, ideal_prime_eq_lem_40 K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (ideal_prime_inj_eq_lem K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - zetaLseriesDef_6 K w p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [zeta_lseries_eq_of_prime_lem K w (ideal_prime_eq_lem_40 K P.1), zeta_lseries_eq_of_ideal_prime_lem]
  · have h1 : IsIdealPrimeExistsPred28 K w p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [zeta_lseries_eq_of_prime_lem K w p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := ideal_prime_ne_lem_10 K h1
    exact ⟨P, Subtype.ext hP⟩

theorem dedekind_zeta_ideal_prime_ne_lem {w : ℂ} (hw : 1 < w.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w))) = dedekindZeta K w := by
  rw [← ideal_prime_ne_of_sum_lem K w,
    EulerProduct.exp_tsum_primes_log_eq_tsum (norm_prop_lem_2 K hw), ideal_ne_of_sum_lem K w,
    ideal_ne_of_dedekind_zeta_sum_lem K hw]

end AnalyticZeroFree
