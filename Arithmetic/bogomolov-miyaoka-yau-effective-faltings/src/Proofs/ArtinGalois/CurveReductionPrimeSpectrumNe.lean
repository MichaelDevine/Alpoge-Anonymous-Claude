module
public import Proofs.ArtinGalois.CurveReductionMatrixLinearNs2866
public import Proofs.WittSubspace.CurveReductionFinPlaceIff

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem prime_spectrum_val_ne_of_ideal_lem {c : 𝓞 F} (hc : c ≠ 0) (l : HeightOneSpectrum (𝓞 F)) :
    ∃ a : 𝓞 F, a ∉ l.asIdeal ∧ ∀ l' : HeightOneSpectrum (𝓞 F), l' ≠ l →
      l'.valuation F (algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F c) ≤ 1 := by
  classical
  have hI : Ideal.span {c} ≠ ⊥ := by simpa using hc
  obtain ⟨Q, hQ, h_eq_hyp_6320⟩ := Ideal.eq_prime_pow_mul_coprime hI l.asIdeal
  have hQl : ¬ Q ≤ l.asIdeal := fun h => l.isMaximal.ne_top (by rwa [sup_eq_left.mpr h] at hQ)
  obtain ⟨a, h_le_hyp_7376, matrix_linear_ne_zero_lem_686⟩ := SetLike.not_le_iff_exists.mp hQl
  refine ⟨a, matrix_linear_ne_zero_lem_686, fun l' hl' => ?_⟩
  have hle : ¬ l.asIdeal ^ Multiset.count l.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {c})) ≤ l'.asIdeal := fun h =>
    hl' (HeightOneSpectrum.ext (l.isMaximal.eq_of_le l'.isPrime.ne_top (l'.isPrime.le_of_pow_le h)).symm)
  obtain ⟨p, hpe, h_step_hyp_50674⟩ := SetLike.not_le_iff_exists.mp hle
  obtain ⟨d, hd⟩ : c ∣ a * p := by
    rw [← Ideal.mem_span_singleton, h_eq_hyp_6320, mul_comm a]
    exact Ideal.mul_mem_mul hpe h_le_hyp_7376
  have hc' : l'.valuation F (algebraMap (𝓞 F) F c) ≠ 0 := by simpa using hc
  have hp : l'.valuation F (algebraMap (𝓞 F) F p) = 1 := (l'.valuation_eq_one_iff_notMem).mpr h_step_hyp_50674
  have core_arithmetic_eq_lem_15176 := congrArg (fun x => l'.valuation F (algebraMap (𝓞 F) F x)) hd
  simp only [map_mul, hp, mul_one] at core_arithmetic_eq_lem_15176
  rw [map_div₀, core_arithmetic_eq_lem_15176, mul_div_cancel_left₀ _ hc']
  exact l'.valuation_le_one d

theorem ideal_mem_of_prime_spectrum_submodule_lem (A : HeightOneSpectrum (𝓞 F) → Submodule (𝓞 F) K)
    (hA : ∀ l (c : F), l.valuation F c ≤ 1 → ∀ s ∈ A l, c • s ∈ A l) {l : HeightOneSpectrum (𝓞 F)} {s : K}
    (hs : s ∈ A l) {c : 𝓞 F} (hc : c ≠ 0) (hcs : c • s ∈ ⨅ l, A l) :
    ∃ a : 𝓞 F, a ∉ l.asIdeal ∧ a • s ∈ ⨅ l, A l := by
  obtain ⟨a, matrix_linear_ne_zero_lem_686, ha⟩ := prime_spectrum_val_ne_of_ideal_lem hc l
  refine ⟨a, matrix_linear_ne_zero_lem_686, (Submodule.mem_iInf _).mpr fun l' => ?_⟩
  rw [← algebraMap_smul F a s]
  by_cases hl' : l' = l
  · subst hl'
    exact hA _ _ (l'.valuation_le_one a) s hs
  · have hc' : algebraMap (𝓞 F) F c ≠ 0 := by simpa using hc
    rw [← div_mul_cancel₀ (algebraMap (𝓞 F) F a) hc', mul_smul, algebraMap_smul]
    exact hA _ _ (ha l' hl') _ ((Submodule.mem_iInf _).mp hcs l')

private theorem mvpoly_poly_le_of_submodule_lem_2 {x y : WithZero (Multiplicative ℤ)} (hx : x < 1) (hy : y ≠ 0) :
    ∃ n : ℕ, x ^ n ≤ y := by
  by_cases h0 : x = 0
  · exact ⟨1, by simp [h0]⟩
  obtain ⟨n, hn⟩ := exists_pow_lt (a := Units.mk0 x h0) (by rw [← Units.val_lt_val]; simpa using hx)
    (Units.mk0 y hy)
  exact ⟨n, by rw [← Units.val_lt_val] at hn; simpa using hn.le⟩

namespace MatrixLinearNs2866

variable {Φ : Type} {S : MatrixLinearNs2866 F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {k m N₀ : ℕ}
  {f : Fin m → K}

private theorem artin_galois_eq_lem_1910 (x : Fin m → F) : ∃ c : 𝓞 F, c ≠ 0 ∧ ∃ y : Fin m → 𝓞 F,
    ∀ a, algebraMap (𝓞 F) F (y a) = algebraMap (𝓞 F) F c * x a := by
  obtain ⟨⟨c, hc0⟩, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) x
  choose y hy using hc
  exact ⟨c, nonZeroDivisors.ne_zero hc0, y, fun a => by rw [hy a, Algebra.smul_def]⟩

theorem ideal_mem_of_submodule_lem (hE : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.submodule_eq_lem_8 E k) {s : K}
    (hs : s ∈ S.core_arithmetic_mem_lem_4 E k l) : ∃ a : 𝓞 F, a ∉ l.asIdeal ∧ a • s ∈ S.submodule_eq_lem_8 E k := by
  have h_le_hyp_566 := hs.1
  rw [← hE, Submodule.mem_span_range_iff_exists_fun] at h_le_hyp_566
  obtain ⟨x, rfl⟩ := h_le_hyp_566
  obtain ⟨c, hc, y, hy⟩ := artin_galois_eq_lem_1910 x
  refine ideal_mem_of_prime_spectrum_submodule_lem (S.core_arithmetic_mem_lem_4 E k) (fun l c hc s hs => artin_galois_mem_of_val_lem_28 hc hs) hs hc ?_
  have : c • ∑ a, x a • f a = ∑ a, y a • f a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← algebraMap_smul F (y a), hy, mul_smul, algebraMap_smul]
  rw [this]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hf a)

theorem val_sum_le_of_submodule_lem (hE : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.submodule_eq_lem_8 E k)
    (hN : ∀ s ∈ S.submodule_eq_lem_8 E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a) {s : K}
    (hs : s ∈ S.core_arithmetic_mem_lem_4 E k l) :
    ∃ c : Fin m → F, (∀ a, l.valuation F (c a) ≤ 1) ∧ (N₀ : F) • s = ∑ a, c a • f a := by
  obtain ⟨a, matrix_linear_ne_zero_lem_686, convex_measure_prop_lem_1812⟩ := ideal_mem_of_submodule_lem hE hf hs
  obtain ⟨c, hc⟩ := hN _ convex_measure_prop_lem_1812
  have polynomial_rings_lt_lem_106 : l.valuation F (algebraMap (𝓞 F) F a) = 1 := (l.valuation_eq_one_iff_notMem).mpr matrix_linear_ne_zero_lem_686
  have ha : algebraMap (𝓞 F) F a ≠ 0 := fun h => by simp [h] at polynomial_rings_lt_lem_106
  refine ⟨fun i => (c i : F) / algebraMap (𝓞 F) F a, fun i => ?_, ?_⟩
  · rw [map_div₀, polynomial_rings_lt_lem_106, div_one]
    exact l.valuation_le_one (c i)
  · calc (N₀ : F) • s = (algebraMap (𝓞 F) F a)⁻¹ • ((N₀ : F) • a • s) := by
          rw [← algebraMap_smul F a s, smul_comm (N₀ : F), inv_smul_smul₀ ha]
      _ = _ := by
          rw [hc, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [smul_smul, div_eq_inv_mul]

theorem artin_galois_mem_of_submodule_val_lem_2 (hE : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.submodule_eq_lem_8 E k)
    {r : F} (hr : l.valuation F r < 1) {s : K} (hs : s ∈ E) : ∃ t : ℕ, r ^ t • s ∈ S.core_arithmetic_mem_lem_4 E k l := by
  rw [← hE, Submodule.mem_span_range_iff_exists_fun] at hs
  obtain ⟨x, rfl⟩ := hs
  obtain ⟨d, hd, y, hy⟩ := artin_galois_eq_lem_1910 x
  have hd' : l.valuation F (algebraMap (𝓞 F) F d) ≠ 0 := by simpa using hd
  obtain ⟨t, ht⟩ := mvpoly_poly_le_of_submodule_lem_2 hr hd'
  refine ⟨t, ?_⟩
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_smul]
  refine artin_galois_mem_of_val_lem_28 ?_ (prime_spectrum_submodule_iff_lem.mp (hf i) l)
  have hx : l.valuation F (algebraMap (𝓞 F) F d) * l.valuation F (x i) ≤ 1 := by
    rw [← map_mul, ← hy]
    exact l.valuation_le_one (y i)
  calc l.valuation F (r ^ t * x i) = l.valuation F r ^ t * l.valuation F (x i) := by rw [map_mul, map_pow]
    _ ≤ l.valuation F (algebraMap (𝓞 F) F d) * l.valuation F (x i) := mul_le_mul_left ht _
    _ ≤ 1 := hx

end MatrixLinearNs2866

end Arithmetic2.CurveReduction
