import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.WittSubspace.WittSubspaceNs708ProdLt46

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640.WittSubspaceNs708

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma prime_spectrum_ideal_ne_lem {p : Ideal (𝓞 K)} (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)

private lemma ideal_iff_lem_60 {p : Ideal (𝓞 K)} (hp : p.IsMaximal) {y : 𝓞 K} (hy : y ≠ 0)
    (a : ℕ) : y ∈ p ^ a ↔ a ≤ ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {y}) p := by
  have hpr : Prime p := Ideal.prime_of_isPrime (prime_spectrum_ideal_ne_lem hp) hp.isPrime
  have hI : Ideal.span {y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hy
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity,
    UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hpr.irreducible hI,
    normalize_eq, Nat.cast_le]
  unfold ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10
  convert Iff.rfl

private lemma ideal_eq_lem_280 {p : Ideal (𝓞 K)} {y y' : 𝓞 K} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {y * y'}) p =
      ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {y}) p + ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {y'}) p := by
  have h1 : Ideal.span {y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hy
  have h2 : Ideal.span {y'} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hy'
  unfold ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10
  rw [← Ideal.span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul h1 h2, Multiset.count_add]

private lemma ideal_prod_le_lem {p : Ideal (𝓞 K)} {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f g : ι → 𝓞 K) (hf : ∀ i ∈ s, f i ≠ 0) (hg : ∀ i ∈ s, g i ≠ 0)
    (h : ∀ i ∈ s, ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {f i}) p ≤
      ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {g i}) p) :
    ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {∏ i ∈ s, f i}) p ≤
      ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {∏ i ∈ s, g i}) p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf' : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have h' : ∀ i ∈ s, ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {f i}) p ≤
        ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {g i}) p := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [ideal_eq_lem_280 (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hf'),
      ideal_eq_lem_280 (hg a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hg')]
    have := ih hf' hg' h'
    have := h a (Finset.mem_insert_self a s)
    omega

theorem ideal_exists_lem_18 {n : ℕ} (hn : 0 < n) {z : 𝓞 K} (hz : IsPrimitiveRoot z n)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {(n : 𝓞 K)}) p ≤ k) (x : 𝓞 K) (hx : x ^ n - 1 ∈ p ^ k) :
    ∃ j < n, x - z ^ j ∈ p ^ (k - ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {(n : 𝓞 K)}) p) := by
  classical
  by_cases h0 : x ^ n - 1 = 0
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨j, hj, h_step_hyp_34420⟩ := hz.eq_pow_of_pow_eq_one (sub_eq_zero.mp h0)
    exact ⟨j, hj, by rw [h_step_hyp_34420, sub_self]; exact Ideal.zero_mem _⟩
  have coeff_ne_zero_of_val_lem : ∀ i, x - z ^ i ≠ 0 := by
    intro i hi
    apply h0
    rw [sub_eq_zero.mp hi, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self]
  obtain ⟨hP1, hP2⟩ := Deduction.WittSubspaceNs668.CoreArithmeticNs640.WittSubspaceNs708.prod_lt_lem_46 hn hz
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range n)
    (fun i => ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {x - z ^ i}) p) (Finset.nonempty_range_iff.mpr hn.ne')
  have hjn : j < n := Finset.mem_range.mp hj
  refine ⟨j, hjn, ?_⟩
  rw [ideal_iff_lem_60 hp (coeff_ne_zero_of_val_lem j)]
  have schemes_curves_mem_lem_272 := (ideal_iff_lem_60 hp h0 k).mp hx
  rw [← hP1 x, ← Finset.mul_prod_erase _ _ hj,
    ideal_eq_lem_280 (coeff_ne_zero_of_val_lem j) (Finset.prod_ne_zero_iff.mpr fun i _ => coeff_ne_zero_of_val_lem i)] at schemes_curves_mem_lem_272
  have hdiff : ∀ i ∈ (Finset.range n).erase j, z ^ j - z ^ i ≠ 0 := by
    intro i hi h
    have hi' := Finset.mem_erase.mp hi
    exact hi'.1 (hz.pow_inj (Finset.mem_range.mp hi'.2) hjn (sub_eq_zero.mp h).symm)
  have hle := ideal_prod_le_lem (p := p) ((Finset.range n).erase j) (fun i => x - z ^ i)
    (fun i => z ^ j - z ^ i) (fun i _ => coeff_ne_zero_of_val_lem i) hdiff (by
      intro i hi
      have hi' := Finset.mem_erase.mp hi
      set m := ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {x - z ^ i}) p
      have h1 : x - z ^ i ∈ p ^ m := (ideal_iff_lem_60 hp (coeff_ne_zero_of_val_lem i) m).mpr le_rfl
      have h2 : x - z ^ j ∈ p ^ m := (ideal_iff_lem_60 hp (coeff_ne_zero_of_val_lem j) m).mpr (hmax i hi'.2)
      have h3 : z ^ j - z ^ i ∈ p ^ m := by
        have := Ideal.sub_mem _ h1 h2
        rwa [sub_sub_sub_cancel_left] at this
      exact (ideal_iff_lem_60 hp (hdiff i hi) m).mp h3)
  rw [hP2 j hjn, Ideal.span_singleton_mul_right_unit ((hz.isUnit hn.ne').pow _)] at hle
  omega

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640.WittSubspaceNs708
