module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.AbelianHeights.CorollariesHelpersLePrimeSpectrum

@[expose] public section

namespace Corollaries.ConvexMeasureNs62


open AbcStatement IsDedekindDomain NumberField Real Module
open scoped Classical

section Helpers

variable {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M] [Algebra L M]

omit [NumberField L] [NumberField M] in
private lemma ideal_iff_of_prime_spectrum_lem_20 (w' : HeightOneSpectrum (𝓞 M)) (w : HeightOneSpectrum (𝓞 L)) :
    IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w ↔ w'.asIdeal.LiesOver w.asIdeal := by
  rw [Ideal.liesOver_iff, Ideal.under_def, eq_comm]
  rfl

private lemma prime_spectrum_abs_finite_lem (w : HeightOneSpectrum (𝓞 L)) :
    {w' : HeightOneSpectrum (𝓞 M) | IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w}.Finite := by
  refine ((IsDedekindDomain.primesOver_finite w.asIdeal (𝓞 M)).preimage
    (f := HeightOneSpectrum.asIdeal) fun a _ b _ h => HeightOneSpectrum.ext h).subset ?_
  intro w' hw'
  exact ⟨w'.isPrime, (ideal_iff_of_prime_spectrum_lem_20 w' w).mp hw'⟩

private lemma prime_spectrum_sum_prop_lem (w : HeightOneSpectrum (𝓞 L)) (c : ℝ) :
    (∑ᶠ w' : HeightOneSpectrum (𝓞 M), if IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w then
        c * ((primeSpectrumIdealPrimeSpectrumDef (F := L) w' : ℝ) * log (Ideal.absNorm w'.asIdeal)) else 0) =
      c * (finrank L M * log (Ideal.absNorm w.asIdeal)) := by
  have hS := prime_spectrum_abs_finite_lem (M := M) w
  rw [finsum_eq_sum_of_support_subset (s := hS.toFinset) _ (Function.support_subset_iff'.mpr
    fun w' hw' => by
      have h' : ¬ IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w := fun h'' => hw' (by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        exact h'')
      simp [h'])]
  rw [Finset.sum_ite_of_true (p := fun w' => IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w) fun w' hw' => (Set.Finite.mem_toFinset hS).mp hw', ← Finset.mul_sum]
  congr 1
  let emb : HeightOneSpectrum (𝓞 M) ↪ Ideal (𝓞 M) :=
    ⟨HeightOneSpectrum.asIdeal, fun a b h => HeightOneSpectrum.ext h⟩
  have hmem : ∀ I, I ∈ hS.toFinset.map emb ↔ I ∈ w.asIdeal.primesOver (𝓞 M) := by
    intro I
    simp only [Finset.mem_map, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w', hw', rfl⟩
      exact ⟨w'.isPrime, (ideal_iff_of_prime_spectrum_lem_20 w' w).mp hw'⟩
    · rintro ⟨hI, hlo⟩
      refine ⟨⟨I, hI, Ideal.ne_bot_of_mem_primesOver w.ne_bot ⟨hI, hlo⟩⟩, ?_, rfl⟩
      exact (ideal_iff_of_prime_spectrum_lem_20 _ w).mpr hlo
  have hsum : ∑ I ∈ hS.toFinset.map emb,
      ((I.ramificationIdx (𝓞 L) : ℕ) : ℝ) * log (Ideal.absNorm I) =
      ∑ w' ∈ hS.toFinset, ((w'.asIdeal.ramificationIdx (𝓞 L) : ℕ) : ℝ) *
        log (Ideal.absNorm w'.asIdeal) :=
    Finset.sum_map _ _ _
  simp only [primeSpectrumIdealPrimeSpectrumDef]
  rw [← hsum, Finset.sum_subtype _ hmem]
  have h_ncard_hyp_4 := Ideal.sum_ramification_inertia_eq_finrank w.asIdeal (𝓞 M)
  rw [← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 M) M] at h_ncard_hyp_4
  have h_abs_hyp_36 : ∀ q : w.asIdeal.primesOver (𝓞 M),
      ((q.1.ramificationIdx (𝓞 L) : ℕ) : ℝ) * log (Ideal.absNorm q.1) =
        ((q.1.ramificationIdx (𝓞 L) * q.1.inertiaDeg (𝓞 L) : ℕ) : ℝ) *
          log (Ideal.absNorm w.asIdeal) := by
    intro q
    have := q.2.1
    have := q.2.2
    rw [← Ideal.absNorm_pow_inertiaDeg w.asIdeal q.1, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun q _ => h_abs_hyp_36 q, ← Finset.sum_mul, ← Nat.cast_sum]
  congr 2

end Helpers

theorem prime_spectrum_sum_mem_lem {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ) :
    (∑ᶠ w' : HeightOneSpectrum (𝓞 M), (∑ w ∈ Z, if IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w then
        g w * primeSpectrumIdealPrimeSpectrumDef (F := L) w' else 0) * log (Ideal.absNorm w'.asIdeal)) /
      finrank ℚ M = (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L := by
  have h_abs_hyp_36 : ∀ w' : HeightOneSpectrum (𝓞 M),
      (∑ w ∈ Z, if IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w then g w * primeSpectrumIdealPrimeSpectrumDef (F := L) w' else 0) *
          log (Ideal.absNorm w'.asIdeal) =
        ∑ w ∈ Z, if IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w then
          g w * ((primeSpectrumIdealPrimeSpectrumDef (F := L) w' : ℝ) * log (Ideal.absNorm w'.asIdeal)) else 0 := by
    intro w'
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  simp_rw [h_abs_hyp_36]
  rw [← sum_finsum_comm Z (fun (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 M)) => if IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w then
      g w * ((primeSpectrumIdealPrimeSpectrumDef (F := L) w' : ℝ) * log (Ideal.absNorm w'.asIdeal)) else 0)]
  swap
  · intro w _
    show (Function.support _).Finite
    refine (prime_spectrum_abs_finite_lem (M := M) w).subset fun w' hw' => ?_
    by_contra h
    exact hw' (by simp [show ¬ IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w from h])
  simp_rw [prime_spectrum_sum_prop_lem]
  have h_eq_hyp_9294 : (finrank L M : ℝ) ≠ 0 := by
    have : 0 < finrank L M := Module.finrank_pos
    positivity
  have hL : (finrank ℚ L : ℝ) ≠ 0 := by
    have : 0 < finrank ℚ L := Module.finrank_pos
    positivity
  rw [← Module.finrank_mul_finrank ℚ L M, Nat.cast_mul]
  field_simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

end Corollaries.ConvexMeasureNs62
