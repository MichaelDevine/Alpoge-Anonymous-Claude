module
public import Proofs.AbelianHeights.ArtinGaloisNs2892AbelianHeights132
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892
open NumberField IsDedekindDomain Module FractionalIdeal
open scoped nonZeroDivisors

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

def primeSpectrumIdealPrimeSpectrumDef_6 (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) : HeightOneSpectrum (𝓞 L') where
  asIdeal := q.1
  isPrime := q.2.1
  ne_bot := by
    haveI := q.2.2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot q.1

def primeSpectrumIdealPrimeSpectrumDef_2 (w' : HeightOneSpectrum (𝓞 L')) : HeightOneSpectrum (𝓞 L) where
  asIdeal := w'.asIdeal.under (𝓞 L)
  isPrime := inferInstance
  ne_bot := fun h => w'.ne_bot (Ideal.eq_bot_of_under_eq_bot h)

theorem artin_galois_eq_of_prime_spectrum_ideal_lem_4 (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) :
    primeSpectrumIdealPrimeSpectrumDef_2 (primeSpectrumIdealPrimeSpectrumDef_6 w q) = w := by
  haveI := q.2.2
  exact HeightOneSpectrum.ext (Ideal.LiesOver.over (P := q.1) (p := w.asIdeal)).symm

theorem artin_galois_eq_of_prime_spectrum_ideal_lem_10 (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) (c : L) :
    placeOrder (primeSpectrumIdealPrimeSpectrumDef_6 w q) (algebraMap L L' c) = (q.1.ramificationIdx (𝓞 L) : ℤ) * placeOrder w c := by
  haveI := q.2.2
  haveI := q.2.1
  haveI : Module.IsTorsionFree (𝓞 L) (𝓞 L') := isTorsionFree_iff_algebraMap_injective.2
    ((RingHom.injective_iff_ker_eq_bot _).2 (RingOfIntegers.ker_algebraMap_eq_bot L L'))
  haveI : (primeSpectrumIdealPrimeSpectrumDef_6 w q).asIdeal.LiesOver w.asIdeal := q.2.2
  have h := HeightOneSpectrum.valuation_liesOver L' w (primeSpectrumIdealPrimeSpectrumDef_6 w q) c
  unfold placeOrder
  rw [← h, WithZero.log_pow, nsmul_eq_mul, show (primeSpectrumIdealPrimeSpectrumDef_6 w q).asIdeal = q.1 from rfl,
    Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal q.1 w.ne_bot]
  ring

theorem artin_galois_prop_of_prime_spectrum_ideal_lem_2 (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) :
    IsAbovePlace w (primeSpectrumIdealPrimeSpectrumDef_6 w q) := by
  haveI := q.2.1
  haveI : Module.Finite (𝓞 L) (𝓞 L') := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 L')
  have he : 0 < (q.1.ramificationIdx (𝓞 L) : ℤ) := by exact_mod_cast Ideal.ramificationIdx_pos q.1 (𝓞 L)
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [val_iff_lem_4 _ ((_root_.map_ne_zero _).2 hc), val_iff_lem_4 _ hc, artin_galois_eq_of_prime_spectrum_ideal_lem_10]
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    nlinarith
  · intro h
    positivity

theorem ideal_norm_ideal_eq_of_prime_spectrum_lem_8 (w : HeightOneSpectrum (𝓞 L)) (q : w.asIdeal.primesOver (𝓞 L')) :
    (Ideal.absNorm (primeSpectrumIdealPrimeSpectrumDef_6 w q).asIdeal : ℝ) = (Ideal.absNorm w.asIdeal : ℝ) ^ q.1.inertiaDeg (𝓞 L) := by
  haveI := q.2.1
  haveI := q.2.2
  haveI : Module.Finite (𝓞 L) (𝓞 L') := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 L')
  have h := Ideal.absNorm_pow_inertiaDeg (p := w.asIdeal) (q := q.1)
  change (Ideal.absNorm q.1 : ℝ) = _
  rw [← h]
  push_cast
  rfl

theorem ideal_norm_ideal_mem_of_prime_spectrum_lem_8 {I : FractionalIdeal (𝓞 L')⁰ L'} (hI : I ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 L')))
    (hT : ∀ v, count L' v I ≠ 0 → v ∈ T) :
    Real.log (absNorm I : ℝ) = ∑ v ∈ T, (count L' v I : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  have hfac := finprod_heightOneSpectrum_factorization' (K := L') hI
  have hsub : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 L') =>
      (v.asIdeal : FractionalIdeal (𝓞 L')⁰ L') ^ count L' v I) ⊆ T := by
    intro v core_arithmetic_eq_lem_15176
    by_contra h_step_hyp_43026
    exact core_arithmetic_eq_lem_15176 (by dsimp only; rw [show count L' v I = 0 from by_contra fun h => h_step_hyp_43026 (hT v h), zpow_zero])
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at hfac
  conv_lhs => rw [← hfac]
  rw [map_prod, Rat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow]
  · intro v _
    rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast]
    exact zpow_ne_zero _ (Nat.cast_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem artin_galois_eq_lem_6770 : PrimeSpectrumIdealNormIdealStruct20 := by
  intro L L' _ _ _ _ _ I hI0
  classical
  haveI : Module.Finite (𝓞 L) (𝓞 L') := Module.Finite.of_restrictScalars_finite ℤ (𝓞 L) (𝓞 L')
  haveI : Module.IsTorsionFree (𝓞 L) (𝓞 L') := isTorsionFree_iff_algebraMap_injective.2
    ((RingHom.injective_iff_ker_eq_bot _).2 (RingOfIntegers.ker_algebraMap_eq_bot L L'))
  haveI : ∀ w : HeightOneSpectrum (𝓞 L), Fintype (w.asIdeal.primesOver (𝓞 L')) := fun w => Fintype.ofFinite _
  let ratio : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.primesOver (𝓞 L') → ℝ := fun w q =>
    (count L' (primeSpectrumIdealPrimeSpectrumDef_6 w q) I : ℝ) / (q.1.ramificationIdx (𝓞 L) : ℝ)
  choose IsCoreArithmeticExistsPred526 prop_fld_1984 using fun w : HeightOneSpectrum (𝓞 L) =>
    Finset.exists_max_image Finset.univ (ratio w) Finset.univ_nonempty
  set T := (Filter.eventually_cofinite.1 (finite_factors (K := L') I)).toFinset with h_step_hyp_60652
  have hT : ∀ v, count L' v I ≠ 0 → v ∈ T := fun v h => by simpa [T] using h
  set U := T.image (primeSpectrumIdealPrimeSpectrumDef_2 (L := L))
  have diff_on_diff_exists_lem_8 : ∀ w q, primeSpectrumIdealDef_4 w (primeSpectrumIdealPrimeSpectrumDef_6 w q) I = ratio w q * Real.log (Ideal.absNorm w.asIdeal) := by
    intro w q
    have he : (0 : ℝ) < q.1.ramificationIdx (𝓞 L) := by
      haveI := q.2.1
      exact_mod_cast Ideal.ramificationIdx_pos q.1 (𝓞 L)
    have hP : (0 : ℝ) < placeOrder w (Ideal.absNorm w.asIdeal : L) := by exact_mod_cast ideal_norm_ideal_lt_lem w
    unfold primeSpectrumIdealDef_4
    rw [artin_galois_eq_of_prime_spectrum_ideal_lem_10]
    push_cast
    simp only [ratio]
    field_simp
  have witt_subspace_eq_zero_lem_174 : ∀ w, w ∉ U → primeSpectrumIdealDef_4 w (primeSpectrumIdealPrimeSpectrumDef_6 w (IsCoreArithmeticExistsPred526 w)) I = 0 := by
    intro w hw
    rw [diff_on_diff_exists_lem_8]
    have h0 : count L' (primeSpectrumIdealPrimeSpectrumDef_6 w (IsCoreArithmeticExistsPred526 w)) I = 0 := by
      by_contra h
      exact hw (Finset.mem_image.2 ⟨_, hT _ h, artin_galois_eq_of_prime_spectrum_ideal_lem_4 w _⟩)
    simp [ratio, h0]
  have hsupp : Function.support (fun w => primeSpectrumIdealDef_4 w (primeSpectrumIdealPrimeSpectrumDef_6 w (IsCoreArithmeticExistsPred526 w)) I) ⊆ U := fun w hw => by
    by_contra h
    exact hw (witt_subspace_eq_zero_lem_174 w h)
  refine ⟨fun w => primeSpectrumIdealPrimeSpectrumDef_6 w (IsCoreArithmeticExistsPred526 w), fun w => artin_galois_prop_of_prime_spectrum_ideal_lem_2 w _, U.finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, ideal_norm_ideal_mem_of_prime_spectrum_lem_8 hI0 T hT,
    ← Finset.sum_fiberwise_of_maps_to (g := primeSpectrumIdealPrimeSpectrumDef_2 (L := L)) (t := U) (fun v core_arithmetic_eq_lem_15176 => Finset.mem_image_of_mem _ core_arithmetic_eq_lem_15176)]
  have hd : finrank ℚ L' = finrank ℚ L * finrank L L' := (Module.finrank_mul_finrank ℚ L L').symm
  have h_step_hyp_20084 : finrank (𝓞 L) (𝓞 L') = finrank L L' := (IsFractionRing.finrank_eq (𝓞 L) L (𝓞 L') L').symm
  have h_lt_hyp_842 : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  have h_lt_hyp_998 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hinner : ∑ v ∈ T with primeSpectrumIdealPrimeSpectrumDef_2 v = w, (count L' v I : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      ∑ q : w.asIdeal.primesOver (𝓞 L'),
        (count L' (primeSpectrumIdealPrimeSpectrumDef_6 w q) I : ℝ) * Real.log (Ideal.absNorm (primeSpectrumIdealPrimeSpectrumDef_6 w q).asIdeal) := by
    refine Finset.sum_bij_ne_zero (fun v core_arithmetic_eq_lem_15176 _ => ⟨v.asIdeal, v.isPrime, ⟨by
        rw [← (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2]
        rfl⟩⟩) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ _ => rfl)
    · intro a _ _ b _ _ h
      exact HeightOneSpectrum.ext (congrArg Subtype.val h)
    · intro q _ hq
      refine ⟨primeSpectrumIdealPrimeSpectrumDef_6 w q, Finset.mem_filter.2 ⟨hT _ fun h0 => hq (by rw [h0]; simp),
        artin_galois_eq_of_prime_spectrum_ideal_lem_4 w q⟩, hq, rfl⟩
  have h_log_le_hyp_632 : 0 ≤ Real.log (Ideal.absNorm w.asIdeal : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)))
  have hbound : ∑ q : w.asIdeal.primesOver (𝓞 L'),
      (count L' (primeSpectrumIdealPrimeSpectrumDef_6 w q) I : ℝ) * Real.log (Ideal.absNorm (primeSpectrumIdealPrimeSpectrumDef_6 w q).asIdeal) ≤
        (finrank L L' : ℝ) * (ratio w (IsCoreArithmeticExistsPred526 w) * Real.log (Ideal.absNorm w.asIdeal)) := by
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 L) (S := 𝓞 L') w.asIdeal
    rw [h_step_hyp_20084] at hsum
    calc _ = ∑ q : w.asIdeal.primesOver (𝓞 L'), ((q.1.ramificationIdx (𝓞 L) * q.1.inertiaDeg (𝓞 L) : ℕ) : ℝ) *
          (ratio w q * Real.log (Ideal.absNorm w.asIdeal)) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have he : (0 : ℝ) < q.1.ramificationIdx (𝓞 L) := by
            haveI := q.2.1
            exact_mod_cast Ideal.ramificationIdx_pos q.1 (𝓞 L)
          rw [ideal_norm_ideal_eq_of_prime_spectrum_lem_8, Real.log_pow]
          simp only [ratio]
          push_cast
          field_simp
      _ ≤ ∑ q : w.asIdeal.primesOver (𝓞 L'), ((q.1.ramificationIdx (𝓞 L) * q.1.inertiaDeg (𝓞 L) : ℕ) : ℝ) *
          (ratio w (IsCoreArithmeticExistsPred526 w) * Real.log (Ideal.absNorm w.asIdeal)) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((prop_fld_1984 w).2 q (Finset.mem_univ _)) h_log_le_hyp_632) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, hsum]
  rw [hinner, diff_on_diff_exists_lem_8, hd, Nat.cast_mul]
  rw [show (finrank ℚ L : ℝ) / (finrank ℚ L * finrank L L') = 1 / finrank L L' by field_simp,
    div_mul_eq_mul_div, one_mul, div_le_iff₀ h_lt_hyp_842]
  linarith

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892
