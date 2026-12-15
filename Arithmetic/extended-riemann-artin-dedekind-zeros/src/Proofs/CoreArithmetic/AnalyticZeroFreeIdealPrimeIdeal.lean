module

public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Proofs.ZetaLSeries.AnalyticZeroFreeIdealTendstoCard

@[expose] public section

namespace AnalyticZeroFree

open Filter Ideal NumberField

variable (K : Type*) [Field K] [NumberField K]

noncomputable def IsIdealPrimeIdealNePred2 (P : Ideal (𝓞 K)) (w : ℂ) : ℂ :=
  if (absNorm P).Prime then (absNorm P : ℂ) ^ (-w) else 0

theorem ideal_prime_ne_lem_4 {s : ℝ} (hs : 1 < s) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ (absNorm P.1 : ℝ) ^ (-s) :=
  (prime_spectrum_ideal_norm_ideal_eq_lem_10 K hs).comp_injective
    (i := fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨P.1, P.2.2⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥}))
    fun P Q h ↦ by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h

theorem ideal_prime_ne_lem_14 {w : ℂ} (hw : 1 < w.re) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ IsIdealPrimeIdealNePred2 K P.1 w := by
  refine (ideal_prime_ne_lem_4 K hw).of_norm_bounded fun P ↦ ?_
  unfold IsIdealPrimeIdealNePred2
  split_ifs
  · rw [Complex.norm_natCast_cpow_of_pos (ideal_norm_ideal_lt_lem_4 K ⟨P.1, P.2.2⟩), Complex.neg_re]
  · rw [norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

abbrev IdealPrimeStruct6 : Type _ :=
  {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // (absNorm P.1).Prime}

noncomputable def idealPrimeDef_12 (x : IdealPrimeStruct6 K) : Nat.Primes := ⟨absNorm x.1.1, x.2⟩

noncomputable def idealPrimePrimeDef_2 (p : Nat.Primes) :
    {x : IdealPrimeStruct6 K // idealPrimeDef_12 K x = p} ≃
      {P : Ideal (𝓞 K) // P.IsPrime ∧ absNorm P = p} where
  toFun x := ⟨x.1.1.1, x.1.1.2.1, congrArg Subtype.val x.2⟩
  invFun P := ⟨⟨⟨P.1, P.2.1, zeta_lseries_ne_of_ideal_lem K P.2.2 p.2.ne_zero⟩, by rw [P.2.2]; exact p.2⟩,
    Subtype.ext P.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance h_step_hyp_44212 (p : Nat.Primes) :
    Finite {x : IdealPrimeStruct6 K // idealPrimeDef_12 K x = p} := by
  have : Finite {P : Ideal (𝓞 K) // P.IsPrime ∧ absNorm P = p} :=
    Finite.of_injective (fun P ↦ (⟨P.1, P.2.2⟩ : {I : Ideal (𝓞 K) // absNorm I = p}))
      fun P Q h ↦ Subtype.ext (by simpa using h)
  exact Finite.of_equiv _ (idealPrimePrimeDef_2 K p).symm

theorem prime_prop_of_ideal_lem_18 {w : ℂ} (hw : 1 < w.re) :
    ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, IsIdealPrimeIdealNePred2 K P.1 w =
      ∑' p : Nat.Primes, (idealNormIdealPrimeDef K p : ℂ) * (p : ℂ) ^ (-w) := by
  have h1 : ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, IsIdealPrimeIdealNePred2 K P.1 w =
      ∑' x : IdealPrimeStruct6 K, (absNorm x.1.1 : ℂ) ^ (-w) := by
    rw [← Subtype.val_injective.tsum_eq (f := fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      IsIdealPrimeIdealNePred2 K P.1 w) fun P hP ↦ ?_]
    · exact tsum_congr fun x ↦ by simp [IsIdealPrimeIdealNePred2, x.2]
    · by_contra h
      apply hP
      have hn : ¬ (absNorm P.1).Prime := fun hp ↦ h ⟨⟨P, hp⟩, rfl⟩
      simp [IsIdealPrimeIdealNePred2, hn]
  have hs : Summable fun x : IdealPrimeStruct6 K ↦ (absNorm x.1.1 : ℂ) ^ (-w) := by
    refine ((ideal_prime_ne_lem_4 K hw).comp_injective Subtype.val_injective).of_norm_bounded
      fun x ↦ ?_
    rw [Complex.norm_natCast_cpow_of_pos (ideal_norm_ideal_lt_lem_4 K ⟨x.1.1, x.1.2.2⟩), Complex.neg_re]
    rfl
  have h2 := ((Equiv.sigmaFiberEquiv (idealPrimeDef_12 K)).hasSum_iff.mpr hs.hasSum).sigma
    fun p ↦ (Summable.of_finite).hasSum
  rw [h1, ← h2.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hc : ∀ y : {x : IdealPrimeStruct6 K // idealPrimeDef_12 K x = p},
      (absNorm ((Equiv.sigmaFiberEquiv (idealPrimeDef_12 K)) ⟨p, y⟩).1.1 : ℂ) ^ (-w) =
        (p : ℂ) ^ (-w) := fun y ↦ by
    have h3 : absNorm y.1.1.1 = (p : ℕ) := congrArg Subtype.val y.2
    show (absNorm y.1.1.1 : ℂ) ^ (-w) = _
    rw [h3]
  refine (tsum_congr hc).trans ?_
  rw [tsum_const, nsmul_eq_mul, Nat.card_congr (idealPrimePrimeDef_2 K p)]
  rfl

end AnalyticZeroFree
