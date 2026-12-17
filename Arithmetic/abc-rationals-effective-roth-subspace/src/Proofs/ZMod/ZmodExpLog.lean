import Proofs.Metric.ZmodDistLogDefs2

noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

def auxDef_3116 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.AuxNs6862 m q → m ≤ m' → (∀ P ∈ S.aux_sym_5528, q P → q' P) →
  S.AuxNs6862 m' q'

def auxDef_13168 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.AuxNs6862 m q → S.AuxNs6862 m' q' →
  S.AuxNs6862 (m + m') fun P => q P ∧ q' P

def finsetCardDef_73 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n)
  {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.AuxNs6862 m (r i)) →
  S.AuxNs6862 (s.card * m) fun P => ∀ i ∈ s, r i P

def cardDef_102 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) (m : ℝ)
  (q : Nat.Primes → Prop), S.AuxNs6862 m q → m < S.aux_sym_5528.card → ∃ P ∈ S.aux_sym_5528, q P

def auxDef_9521 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n)
  (q : Nat.Primes → Prop), (∀ P ∈ S.aux_sym_5528, q P) → S.AuxNs6862 0 q

def logFinsetSumDef_2 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n)
  (f : Nat.Primes → ℝ) (T ε : ℝ), (∀ P, 0 ≤ f P) → 0 < ε →
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.AuxNs6862 (2 * T / ε) fun P => f P ≤ ε

def zmodExpDef_2 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) (u : ℤ)
  (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.AuxNs6862 (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

theorem aux_lem_28398 : auxDef_3116 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ hm h_step_55426
  exact ⟨B, hB.trans hm, fun P hP h_step_55255 => h_step_55426 P hP (hq P hP h_step_55255)⟩

theorem aux_lem_5786 : auxDef_13168 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ ⟨B', hB', hq'⟩
  refine ⟨B ∪ B', ?_, fun P hP h_step_55255 => ?_⟩
  · have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at h_step_55255
    exact ⟨hq P hP h_step_55255.1, hq' P hP h_step_55255.2⟩

theorem aux_lem_1506 : finsetCardDef_73 := by
  intro A d n S ι s m r h
  choose! B hB hr using h
  refine ⟨s.biUnion B, ?_, fun P hP h_step_55255 i hi =>
    hr i hi P hP fun hPi => h_step_55255 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ∑ i ∈ s, ((B i).card : ℝ) := mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

theorem aux_lem_20892 : cardDef_102 := by
  rintro A d n S m q ⟨B, hB, hq⟩ hm
  have hlt : B.card < S.aux_sym_5528.card := mod_cast hB.trans_lt hm
  obtain ⟨P, hP, h_step_55255⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨P, hP, hq P hP h_step_55255⟩

theorem aux_lem_2846 : auxDef_9521 :=
  fun _S _q h => ⟨∅, by simp, fun P hP _ => h P hP⟩

private theorem card_le_of_log_finset_lem_5 (s : Finset Nat.Primes) (f : Nat.Primes → ℝ)
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (hε : 0 < ε)
    (h : ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) :
    ((s.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  rw [le_div_iff₀ hε]
  have hsum : (s.filter fun P => ε < f P).card • (ε / 2) ≤
      ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) :=
    Finset.card_nsmul_le_sum _ _ _ fun P hP => by
      have := aux_sym_4249.AuxNs1028.AuxNs6862.log_le_lem_324 P.2
      have hP := (Finset.mem_filter.1 hP).2
      nlinarith
  have hsub : ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) ≤
      ∑ P ∈ s, f P * Real.log (P : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (hf P) (Real.log_natCast_nonneg _)
  rw [nsmul_eq_mul] at hsum
  linarith

theorem aux_lem_19811 : logFinsetSumDef_2 := by
  intro A d n S f T ε hf hε hT
  exact ⟨S.aux_sym_5528.filter fun P => ε < f P,
    card_le_of_log_finset_lem_5 S.aux_sym_5528 f hf hε (hT S.aux_sym_5528),
    fun P hP h_step_55255 => not_lt.1 fun h => h_step_55255 (Finset.mem_filter.2 ⟨hP, h⟩)⟩

theorem aux_lem_5664 : zmodExpDef_2 := by
  intro A d n S u T hu h_step_3958
  refine ⟨S.aux_sym_5528.filter fun P => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP h_step_55255 => ?_⟩
  · have hc : (S.aux_sym_5528.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤
        u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        fun _ _ _ _ h => Subtype.ext h
      exact Nat.mem_primeFactors.2 ⟨P.2, Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2,
        Int.natAbs_ne_zero.2 hu⟩
    exact (Nat.cast_le.2 hc).trans (aux_sym_4249.AuxNs1028.AuxNs6862.card_le_lem_128 hu h_step_3958)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => h_step_55255 (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left

end aux_sym_4781
