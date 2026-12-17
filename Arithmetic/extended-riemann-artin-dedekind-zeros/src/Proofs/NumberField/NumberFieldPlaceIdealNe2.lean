import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlacePolyLt4

namespace AuxNs288.AuxNs3937.AuxNs1215.AuxNs4151

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma ne_of_ideal_lem_6 {p : Ideal (𝓞 K)} (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)

private lemma ideal_iff_lem_9 {p : Ideal (𝓞 K)} (hp : p.IsMaximal) {y : 𝓞 K} (hy : y ≠ 0)
    (a : ℕ) : y ∈ p ^ a ↔ a ≤ AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {y}) p := by
  have hpr : Prime p := Ideal.prime_of_isPrime (ne_of_ideal_lem_6 hp) hp.isPrime
  have hI : Ideal.span {y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hy
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity,
    UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hpr.irreducible hI,
    normalize_eq, Nat.cast_le]
  unfold AuxNs3766.AuxNs5869.aux_sym_199
  convert Iff.rfl

private lemma ideal_lem_19 {p : Ideal (𝓞 K)} {y y' : 𝓞 K} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {y * y'}) p =
      AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {y}) p + AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {y'}) p := by
  have h1 : Ideal.span {y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hy
  have h2 : Ideal.span {y'} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hy'
  unfold AuxNs3766.AuxNs5869.aux_sym_199
  rw [← Ideal.span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul h1 h2, Multiset.count_add]

private lemma ideal_prod_le_of_finset_lem {p : Ideal (𝓞 K)} {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f g : ι → 𝓞 K) (hf : ∀ i ∈ s, f i ≠ 0) (hg : ∀ i ∈ s, g i ≠ 0)
    (h : ∀ i ∈ s, AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {f i}) p ≤
      AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {g i}) p) :
    AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {∏ i ∈ s, f i}) p ≤
      AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {∏ i ∈ s, g i}) p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf' : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have h' : ∀ i ∈ s, AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {f i}) p ≤
        AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {g i}) p := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [ideal_lem_19 (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hf'),
      ideal_lem_19 (hg a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hg')]
    have := ih hf' hg' h'
    have := h a (Finset.mem_insert_self a s)
    omega

theorem ideal_lt_lem_5 {n : ℕ} (hn : 0 < n) {z : 𝓞 K} (hz : IsPrimitiveRoot z n)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {(n : 𝓞 K)}) p ≤ k) (x : 𝓞 K) (hx : x ^ n - 1 ∈ p ^ k) :
    ∃ j < n, x - z ^ j ∈ p ^ (k - AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {(n : 𝓞 K)}) p) := by
  classical
  by_cases h0 : x ^ n - 1 = 0
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨j, hj, h_step_30343⟩ := hz.eq_pow_of_pow_eq_one (sub_eq_zero.mp h0)
    exact ⟨j, hj, by rw [h_step_30343, sub_self]; exact Ideal.zero_mem _⟩
  have aux_sym_8036 : ∀ i, x - z ^ i ≠ 0 := by
    intro i hi
    apply h0
    rw [sub_eq_zero.mp hi, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self]
  obtain ⟨hP1, hP2⟩ := AuxNs288.AuxNs3937.AuxNs1215.AuxNs4151.finset_prod_lt_lem_5 hn hz
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range n)
    (fun i => AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {x - z ^ i}) p) (Finset.nonempty_range_iff.mpr hn.ne')
  have hjn : j < n := Finset.mem_range.mp hj
  refine ⟨j, hjn, ?_⟩
  rw [ideal_iff_lem_9 hp (aux_sym_8036 j)]
  have aux_sym_6640 := (ideal_iff_lem_9 hp h0 k).mp hx
  rw [← hP1 x, ← Finset.mul_prod_erase _ _ hj,
    ideal_lem_19 (aux_sym_8036 j) (Finset.prod_ne_zero_iff.mpr fun i _ => aux_sym_8036 i)] at aux_sym_6640
  have hdiff : ∀ i ∈ (Finset.range n).erase j, z ^ j - z ^ i ≠ 0 := by
    intro i hi h
    have hi' := Finset.mem_erase.mp hi
    exact hi'.1 (hz.pow_inj (Finset.mem_range.mp hi'.2) hjn (sub_eq_zero.mp h).symm)
  have hle := ideal_prod_le_of_finset_lem (p := p) ((Finset.range n).erase j) (fun i => x - z ^ i)
    (fun i => z ^ j - z ^ i) (fun i _ => aux_sym_8036 i) hdiff (by
      intro i hi
      have hi' := Finset.mem_erase.mp hi
      set m := AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {x - z ^ i}) p
      have h1 : x - z ^ i ∈ p ^ m := (ideal_iff_lem_9 hp (aux_sym_8036 i) m).mpr le_rfl
      have h2 : x - z ^ j ∈ p ^ m := (ideal_iff_lem_9 hp (aux_sym_8036 j) m).mpr (hmax i hi'.2)
      have h3 : z ^ j - z ^ i ∈ p ^ m := by
        have := Ideal.sub_mem _ h1 h2
        rwa [sub_sub_sub_cancel_left] at this
      exact (ideal_iff_lem_9 hp (hdiff i hi) m).mp h3)
  rw [hP2 j hjn, Ideal.span_singleton_mul_right_unit ((hz.isUnit hn.ne').pow _)] at hle
  omega

end

end AuxNs288.AuxNs3937.AuxNs1215.AuxNs4151
