module
public import Proofs.ArtinGalois.FMatrixMatrix14
public import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

open Corollaries AbcStatement Real NumberField IsDedekindDomain Module
open scoped Classical

namespace AbelianHeightsNs304.F
noncomputable section

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem prime_spectrum_ideal_norm_eq_of_sum_lem_4 {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) : ∑ᶠ w : HeightOneSpectrum (𝓞 L),
    (multiplicity w.asIdeal I : ℝ) * log (Ideal.absNorm w.asIdeal) = log (Ideal.absNorm I) := by
  have hf := prime_spectrum_ideal_abs_ne_zero_lem_2 hI
  have h2 := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
  rw [finprod_eq_prod_of_mulSupport_subset (s := hf.toFinset) _ fun w hw => by
    simp only [Set.Finite.coe_toFinset]
    intro h
    simp [h] at hw] at h2
  have h3 := congrArg (fun J => log (Ideal.absNorm J : ℕ)) h2
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] at h3
  rw [log_prod fun w _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))] at h3
  simp only [log_pow] at h3
  rw [finsum_eq_sum_of_support_subset (s := hf.toFinset) _ fun w hw => by
    simp only [Set.Finite.coe_toFinset]
    intro h
    simp [h] at hw, h3]

theorem prime_norm_exists_lem_2 (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 L)}) = n ^ finrank ℚ L := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)), Algebra.norm_algebraMap,
    RingOfIntegers.rank]
  simp

theorem val_ne_zero_lem_54 : 1 ≤ primeSpectrumIdealPrimeSpectrumDef_10 w := by
  have n : w.valuation L (matrixMatrixDef_14 w : L) ≠ 0 := by simp [(ideal_prime_eq_lem_48 w).ne_zero]
  have h := val_ne_zero_lem_36 w
  rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [primeSpectrumIdealPrimeSpectrumDef_10, valPrimeSpectrumDef_6]
  change 1 ≤ -WithZero.log (w.valuation L (matrixMatrixDef_14 w : L))
  omega

theorem prime_spectrum_ideal_norm_ideal_eq_zero_lem : primeSpectrumIdealPrimeSpectrumDef_10 w ≤ finrank ℚ L := by
  rw [ideal_ne_lem_32, Nat.cast_le, ← Nat.pow_dvd_pow_iff_le_right (ideal_prime_eq_lem_48 w).one_lt, ← prime_norm_exists_lem_2]
  refine (pow_dvd_pow_of_dvd ((polynomial_rings_mem_of_log_lem w _).1 (Ideal.absNorm_mem _)) _).trans ?_
  rw [← map_pow]
  exact map_dvd _ (pow_multiplicity_dvd _ _)

theorem prime_spectrum_eq_zero_of_prime_lem {l : ℕ} (hl : l.Prime) :
    card_le_lem_14 (fun w : HeightOneSpectrum (𝓞 L) => if valPrimeSpectrumDef_6 w (l : L) = 0 then 0 else primeSpectrumIdealPrimeSpectrumDef_10 w) = log l := by
  have convexMeasureDef_642 : (l : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have d : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have h := prime_spectrum_ideal_norm_eq_of_sum_lem_4 (Ideal.span_singleton_eq_bot.not.2 convexMeasureDef_642)
  rw [prime_norm_exists_lem_2, Nat.cast_pow, log_pow] at h
  rw [card_le_lem_14, div_eq_iff d, mul_comm (log l), ← h]
  refine finsum_congr fun w => ?_
  congr 1
  have e := nat_deg_le_lem_122 w convexMeasureDef_642
  rw [map_natCast] at e
  split_ifs with c
  · exact_mod_cast c.symm.trans e
  · have : matrixMatrixDef_14 w = l := by
      refine (Nat.prime_dvd_prime_iff_eq (ideal_prime_eq_lem_48 w) hl).1 ((polynomial_rings_mem_of_log_lem w l).1 ?_)
      by_contra n
      have := val_eq_lem w n
      rw [map_natCast] at this
      simp [valPrimeSpectrumDef_6, this] at c
    rw [ideal_ne_lem_32, this]
    simp

variable {K : Type} [Field K] [NumberField K] [Algebra K L]

theorem abelian_heights_eq_of_prime_spectrum_supp_lem {u : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 K)} (hu : ∀ w, IsPrimeSpectrumIdealPrimeSpectrumEqPred w (u w))
    {g : HeightOneSpectrum (𝓞 K) → ℝ} (hg : g.support.Finite) :
    card_le_lem_14 (fun w => primeSpectrumIdealPrimeSpectrumDef (F := K) w * g (u w)) = card_le_lem_14 g := by
  have : FiniteDimensional K L := Module.Finite.right ℚ K L
  have iff (w v) : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v ↔ u w = v :=
    ⟨fun h => HeightOneSpectrum.ext ((hu w).symm.trans h), fun h => h ▸ hu w⟩
  have h (v : HeightOneSpectrum (𝓞 K)) := prime_spectrum_sum_exists_lem (L := L) {v} (Set.finite_singleton v)
  simp only [Set.mem_singleton_iff, exists_eq_left, finsum_eq_if, iff] at h
  have e (w) : primeSpectrumIdealPrimeSpectrumDef (F := K) w * g (u w) * log (Ideal.absNorm w.asIdeal) = ∑ v ∈ hg.toFinset,
      g v * if u w = v then (primeSpectrumIdealPrimeSpectrumDef (F := K) w : ℝ) * log (Ideal.absNorm w.asIdeal) else 0 := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
    split_ifs with c
    · ring
    · have : g (u w) = 0 := by simpa using c
      simp [this]
  rw [card_le_lem_14, card_le_lem_14, finsum_congr e, finsum_sum_comm, finsum_eq_sum_of_support_subset _ (s := hg.toFinset)
    (by simpa using Function.support_mul_subset_left _ _), Finset.sum_div, Finset.sum_div]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_finsum, mul_div_assoc, h, finsum_eq_single _ v fun x hx => if_neg hx, if_pos rfl, mul_div_assoc]
  · intro v _
    refine (Ideal.finite_factors (I := v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))) ?_).subset fun w hw => ?_
    · exact (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).not.2 v.ne_bot
    · have : u w = v := by
        by_contra c
        simp [c] at hw
      exact (ideal_iff_lem_62 w K _).2 (dvd_of_eq ((iff w v).2 this))

theorem prime_spectrum_exists_lem_2 (p : ℕ) (j : K) : matrix_linear_eq_of_mvpoly_poly_lem_274 p (algebraMap K L j) = matrix_linear_eq_of_mvpoly_poly_lem_274 p j := by
  have hu : ∀ w : HeightOneSpectrum (𝓞 L), ∃ v : HeightOneSpectrum (𝓞 K), IsPrimeSpectrumIdealPrimeSpectrumEqPred w v := fun w =>
    have := w.isPrime
    ⟨⟨w.asIdeal.comap (algebraMap _ _), inferInstance, mt Ideal.eq_bot_of_under_eq_bot w.ne_bot⟩, rfl⟩
  choose u hu using hu
  rw [matrix_linear_eq_of_mvpoly_poly_lem_274, matrix_linear_eq_of_mvpoly_poly_lem_274, ← abelian_heights_eq_of_prime_spectrum_supp_lem hu]
  · congr 1
    funext w
    have o := abelian_heights_eq_of_prime_spectrum_lem_44 (hu w)
    have r : matrixMatrixDef_14 w = matrixMatrixDef_14 (u w) := by
      refine (Nat.prime_dvd_prime_iff_eq (ideal_prime_eq_lem_48 w) (ideal_prime_eq_lem_48 _)).1 ((polynomial_rings_mem_of_log_lem w _).1 ?_)
      have := (polynomial_rings_mem_of_log_lem (u w) _).2 dvd_rfl
      rwa [← hu w, Ideal.mem_comap, map_natCast] at this
    have e : primeSpectrumIdealPrimeSpectrumDef_10 w = primeSpectrumIdealPrimeSpectrumDef (F := K) w * primeSpectrumIdealPrimeSpectrumDef_10 (u w) := by
      rw [primeSpectrumIdealPrimeSpectrumDef_10, primeSpectrumIdealPrimeSpectrumDef_10, ← o, map_natCast]
      exact congrArg (fun n : ℕ => valPrimeSpectrumDef_6 w (n : L)) r
    have e0 : (0 : ℤ) < primeSpectrumIdealPrimeSpectrumDef (F := K) w := by
      refine (Nat.cast_nonneg _).lt_of_ne fun h => ?_
      have := val_ne_zero_lem_54 w
      rw [e, ← h] at this
      simp at this
    have a : (6 * p : L) = algebraMap K L (6 * p) := by simp [map_ofNat]
    rw [a, o, o, e, mul_ite, mul_zero]
    push_cast
    refine if_congr (and_congr ⟨fun h => ?_, fun h => ?_⟩ (mul_eq_zero_iff_left e0.ne')) rfl rfl <;> nlinarith
  · refine (HeightOneSpectrum.Support.finite (𝓞 K) j).subset fun v core_arithmetic_eq_lem_15176 => ?_
    have h : valPrimeSpectrumDef_6 v j < 0 := by
      by_contra c
      simp [c] at core_arithmetic_eq_lem_15176
    have n : v.valuation K j ≠ 0 := fun n ↦ by simp [valPrimeSpectrumDef_6, n] at h
    change 1 < v.valuation K j
    rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    simpa [valPrimeSpectrumDef_6] using h

theorem core_arithmetic_exists_lem_704 (ι : L →+* ℂ) : ∃ O : ValuationSubring ℂ, ∀ x,
    (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1) := by
  let V := (w.valuation L).valuationSubring
  obtain ⟨O, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp V.subtype)
  have a (x) : ι x ∈ O ↔ w.valuation L x ≤ 1 := by
    refine ⟨fun hx => ?_, fun hx => h ⟨x, hx⟩⟩
    rcases V.mem_or_inv_mem x with m | m
    · exact m
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    obtain ⟨y, hy⟩ := (loc.map_nonunit ⟨_, m⟩ (IsUnit.of_mul_eq_one ⟨_, hx⟩ (Subtype.ext (by
      simp [x0])))).exists_right_inv
    have : x⁻¹ * y = 1 := congrArg Subtype.val hy
    rw [(inv_mul_eq_one₀ x0).1 this]
    exact y.2
  have e : (O.valuation.comap ι).IsEquiv (w.valuation L) :=
    Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ (O.valuation_le_one_iff _).trans (a x)
  exact ⟨O, fun x => ⟨a x, O.mem_nonunits_iff.trans e.lt_one_iff_lt_one⟩⟩

theorem IsConvexMeasureLtPred44 : TensorLiouvilleNs200 := fun _ _ _ => ⟨fun w => ⟨val_ne_zero_lem_54 w, prime_spectrum_ideal_norm_ideal_eq_zero_lem w⟩, fun _ => prime_spectrum_eq_zero_of_prime_lem,
  fun _ _ _ f p j => letI := f.toAlgebra; prime_spectrum_exists_lem_2 p j, fun ι w => core_arithmetic_exists_lem_704 w ι⟩

end
end AbelianHeightsNs304.F
