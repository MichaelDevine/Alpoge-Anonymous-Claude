import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticNs1672

noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

def IsPrimeLePred32 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.CoreArithmeticNs3990 m q → m ≤ m' → (∀ P ∈ S.IsDisjointAbsPrimeEventuallyPred, q P → q' P) →
  S.CoreArithmeticNs3990 m' q'

def IsPrimeEqPred124 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.CoreArithmeticNs3990 m q → S.CoreArithmeticNs3990 m' q' →
  S.CoreArithmeticNs3990 (m + m') fun P => q P ∧ q' P

def IsPrimeCardMemPred2 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n)
  {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.CoreArithmeticNs3990 m (r i)) →
  S.CoreArithmeticNs3990 (s.card * m) fun P => ∀ i ∈ s, r i P

def IsPrimeCardExistsPred8 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) (m : ℝ)
  (q : Nat.Primes → Prop), S.CoreArithmeticNs3990 m q → m < S.IsDisjointAbsPrimeEventuallyPred.card → ∃ P ∈ S.IsDisjointAbsPrimeEventuallyPred, q P

def IsPrimeMemPred16 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n)
  (q : Nat.Primes → Prop), (∀ P ∈ S.IsDisjointAbsPrimeEventuallyPred, q P) → S.CoreArithmeticNs3990 0 q

def IsLogPrimeSumLePred2 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n)
  (f : Nat.Primes → ℝ) (T ε : ℝ), (∀ P, 0 ≤ f P) → 0 < ε →
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.CoreArithmeticNs3990 (2 * T / ε) fun P => f P ≤ ε

def IsExpAbsZmodNeZeroPred : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) (u : ℤ)
  (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.CoreArithmeticNs3990 (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

theorem combinatorics_graph_eq_lem_5418 : IsPrimeLePred32 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ hm h_step_hyp_62604
  exact ⟨B, hB.trans hm, fun P hP h_le_hyp_15198 => h_step_hyp_62604 P hP (hq P hP h_le_hyp_15198)⟩

theorem card_le_lem_216 : IsPrimeEqPred124 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ ⟨B', hB', hq'⟩
  refine ⟨B ∪ B', ?_, fun P hP h_le_hyp_15198 => ?_⟩
  · have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at h_le_hyp_15198
    exact ⟨hq P hP h_le_hyp_15198.1, hq' P hP h_le_hyp_15198.2⟩

theorem card_sum_le_lem_12 : IsPrimeCardMemPred2 := by
  intro A d n S ι s m r h
  choose! B hB hr using h
  refine ⟨s.biUnion B, ?_, fun P hP h_le_hyp_15198 i hi =>
    hr i hi P hP fun hPi => h_le_hyp_15198 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ∑ i ∈ s, ((B i).card : ℝ) := mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

theorem card_lt_lem_40 : IsPrimeCardExistsPred8 := by
  rintro A d n S m q ⟨B, hB, hq⟩ hm
  have hlt : B.card < S.IsDisjointAbsPrimeEventuallyPred.card := mod_cast hB.trans_lt hm
  obtain ⟨P, hP, h_le_hyp_15198⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨P, hP, hq P hP h_le_hyp_15198⟩

theorem log_prime_card_le_lem_2 : IsPrimeMemPred16 :=
  fun _S _q h => ⟨∅, by simp, fun P hP _ => h P hP⟩

private theorem card_le_of_log_prime_lem_12 (s : Finset Nat.Primes) (f : Nat.Primes → ℝ)
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (hε : 0 < ε)
    (h : ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) :
    ((s.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  rw [le_div_iff₀ hε]
  have hsum : (s.filter fun P => ε < f P).card • (ε / 2) ≤
      ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) :=
    Finset.card_nsmul_le_sum _ _ _ fun P hP => by
      have := PlacedTensorLiouville.Heights.CoreArithmeticNs3990.log_le_of_prime_lem_18 P.2
      have hP := (Finset.mem_filter.1 hP).2
      nlinarith
  have hsub : ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) ≤
      ∑ P ∈ s, f P * Real.log (P : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (hf P) (Real.log_natCast_nonneg _)
  rw [nsmul_eq_mul] at hsum
  linarith

theorem combinatorics_graph_lt_lem_480 : IsLogPrimeSumLePred2 := by
  intro A d n S f T ε hf hε hT
  exact ⟨S.IsDisjointAbsPrimeEventuallyPred.filter fun P => ε < f P,
    card_le_of_log_prime_lem_12 S.IsDisjointAbsPrimeEventuallyPred f hf hε (hT S.IsDisjointAbsPrimeEventuallyPred),
    fun P hP h_le_hyp_15198 => not_lt.1 fun h => h_le_hyp_15198 (Finset.mem_filter.2 ⟨hP, h⟩)⟩

theorem prime_card_le_lem_4 : IsExpAbsZmodNeZeroPred := by
  intro A d n S u T hu h_step_hyp_4510
  refine ⟨S.IsDisjointAbsPrimeEventuallyPred.filter fun P => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP h_le_hyp_15198 => ?_⟩
  · have hc : (S.IsDisjointAbsPrimeEventuallyPred.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤
        u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        fun _ _ _ _ h => Subtype.ext h
      exact Nat.mem_primeFactors.2 ⟨P.2, Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2,
        Int.natAbs_ne_zero.2 hu⟩
    exact (Nat.cast_le.2 hc).trans (PlacedTensorLiouville.Heights.CoreArithmeticNs3990.log_card_le_lem_60 hu h_step_hyp_4510)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => h_le_hyp_15198 (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left

end ExplicitBounds
