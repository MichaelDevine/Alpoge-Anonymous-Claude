import Proofs.WittSubspace.RelativeFormCoreArithmeticModel

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField IsDedekindDomain NNReal

namespace ArtinGaloisNs406

private lemma artin_galois_eq_lem_7222 {e e' : ℝ≥0} (he : e ≠ 0) (matrix_linear_eq_zero_lem_1192 : e' ≠ 0) {f : ℕ} (hf : f ≠ 0)
    (hee : e' = e ^ f) (x : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal matrix_linear_eq_zero_lem_1192 x = WithZeroMulInt.toNNReal he x ^ f := by
  subst hee
  by_cases hx : x = 0
  · rw [WithZeroMulInt.toNNReal_pos_apply _ hx, WithZeroMulInt.toNNReal_pos_apply _ hx, zero_pow hf]
  · rw [WithZeroMulInt.toNNReal_neg_apply _ hx, WithZeroMulInt.toNNReal_neg_apply _ hx, ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]

private def primeSpectrumIdealPrimeSpectrumDef_12 (Q : HeightOneSpectrum (𝓞 B)) : HeightOneSpectrum (𝓞 A) where
  asIdeal := Q.asIdeal.comap (algebraMap (𝓞 A) (𝓞 B))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsMaximal.ne_bot_of_isIntegral_int _

private lemma fin_place_eq_of_prime_spectrum_lem (Q : HeightOneSpectrum (𝓞 B)) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : A, FinitePlace.mk Q (algebraMap A B z) = FinitePlace.mk (primeSpectrumIdealPrimeSpectrumDef_12 Q) z ^ m := by
  have : Q.asIdeal.LiesOver (primeSpectrumIdealPrimeSpectrumDef_12 (A := A) Q).asIdeal := ⟨rfl⟩
  have hf := Ideal.absNorm_pow_inertiaDeg (primeSpectrumIdealPrimeSpectrumDef_12 (A := A) Q).asIdeal Q.asIdeal
  set f := Q.asIdeal.inertiaDeg (𝓞 A)
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro h0
    have := HeightOneSpectrum.one_lt_absNorm Q
    rw [← hf, h0, pow_zero] at this
    exact lt_irrefl _ this
  refine ⟨(primeSpectrumIdealPrimeSpectrumDef_12 (A := A) Q).asIdeal.ramificationIdx' Q.asIdeal * f,
    Nat.mul_pos (Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver Q.asIdeal
      (primeSpectrumIdealPrimeSpectrumDef_12 (A := A) Q).ne_bot)) (Nat.pos_of_ne_zero core_arithmetic_eq_zero_lem_46), fun z => ?_⟩
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding', FinitePlace.norm_embedding',
    ← HeightOneSpectrum.valuation_liesOver (K := A) B (primeSpectrumIdealPrimeSpectrumDef_12 (A := A) Q) Q z, map_pow,
    artin_galois_eq_lem_7222 (HeightOneSpectrum.absNorm_ne_zero (primeSpectrumIdealPrimeSpectrumDef_12 (A := A) Q)) _ core_arithmetic_eq_zero_lem_46 (by exact_mod_cast hf.symm)]
  push_cast
  ring

private lemma artin_galois_eq_of_fin_place_lem_24 (w w' : FinitePlace A) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, w z ^ m = w' z ^ m') : w = w' := by
  rw [← FinitePlace.maximalIdeal_inj]
  ext x
  have key (v : FinitePlace A) {n : ℕ} (hn : 0 < n) : x ∈ v.maximalIdeal.asIdeal ↔ v x ^ n < 1 := by
    rw [← FinitePlace.norm_lt_one_iff_mem A, FinitePlace.norm_embedding_eq,
      pow_lt_one_iff_of_nonneg (apply_nonneg v _) hn.ne']
  rw [key w hm, key w' hm', h]

end ArtinGaloisNs406

open ArtinGaloisNs406 in
theorem artin_galois_eq_lem_5252 : ArtinGaloisNs406 := by
  intro A B _ _ _ _ ι
  let : Algebra A B := ι.toAlgebra
  refine ⟨fun W => ?_, fun W w w' ⟨m, hm, h⟩ ⟨m', hm', h'⟩ => artin_galois_eq_of_fin_place_lem_24 w w' hm hm' fun z => ?_,
    fun w => ?_⟩
  · obtain ⟨m, hm, h⟩ := fin_place_eq_of_prime_spectrum_lem (A := A) W.maximalIdeal
    refine ⟨FinitePlace.mk (primeSpectrumIdealPrimeSpectrumDef_12 W.maximalIdeal), m, hm, fun z => ?_⟩
    rw [← h, FinitePlace.mk_maximalIdeal]
    rfl
  · rw [← h, ← h']
  · obtain ⟨π, hπ⟩ := w.maximalIdeal.valuation_exists_uniformizer A
    exact ⟨π, by simp [order, hπ]⟩

end Arithmetic2.RelativeForm
