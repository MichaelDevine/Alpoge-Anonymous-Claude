import Proofs.SchemesCurves.ParshinSchemeExistsPred4

noncomputable section

namespace Arithmetic2.Parshin.ConvexMeasureNs34

open SmoothCurve AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace SchemesCurvesNs424

local notation "𝐗" => Polynomial.X

theorem ideal_prime_ne_lem_18 : (Ideal.span {(5 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr (by norm_num))

theorem ideal_norm_ideal_ne_zero_lem_4 : Ideal.span {(5 : ℤ)} ≠ ⊥ := by
  simp

def primeSpectrumIdealPrimeDef_4 : IsDedekindDomain.HeightOneSpectrum ℤ :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime (Ideal.prime_of_isPrime ideal_norm_ideal_ne_zero_lem_4 ideal_prime_ne_lem_18)

def ConvexMeasureNs174 : ValuationSubring ℚ := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime ℚ primeSpectrumIdealPrimeDef_4

theorem prime_spectrum_ideal_prime_eq_lem : primeSpectrumIdealPrimeDef_4.asIdeal = Ideal.span {(5 : ℤ)} :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime_asIdeal _

instance ideal_eq_lem_232 : IsLocalization.AtPrime ConvexMeasureNs174 primeSpectrumIdealPrimeDef_4.asIdeal := by
  open IsDedekindDomain.HeightOneSpectrum in
  exact instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
    (K := ℚ) primeSpectrumIdealPrimeDef_4

instance matrix_linear_eq_lem_2910 : IsDiscreteValuationRing ConvexMeasureNs174 :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (prime_spectrum_ideal_prime_eq_lem ▸ ideal_norm_ideal_ne_zero_lem_4) ConvexMeasureNs174

theorem ideal_prime_eq_lem_46 (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : IsUnit (algebraMap ℤ ConvexMeasureNs174 n) :=
  (IsLocalization.AtPrime.isUnit_to_map_iff ConvexMeasureNs174 primeSpectrumIdealPrimeDef_4.asIdeal n).mpr
    (by simpa [Ideal.primeCompl, prime_spectrum_ideal_prime_eq_lem, Ideal.mem_span_singleton] using h)

theorem schemes_curves_eq_lem_562 : ¬ IsUnit (5 : ConvexMeasureNs174) := by
  have := (IsLocalization.AtPrime.isUnit_to_map_iff ConvexMeasureNs174 primeSpectrumIdealPrimeDef_4.asIdeal 5).not.mpr
    (by simp [Ideal.primeCompl, prime_spectrum_ideal_prime_eq_lem])
  simpa using this

theorem core_arithmetic_exists_lem_6 : ConvexMeasureNs174 ≠ ⊤ := by
  intro h
  apply schemes_curves_eq_lem_562
  have hm : ((5 : ℚ))⁻¹ ∈ ConvexMeasureNs174 := h ▸ ValuationSubring.mem_top _
  have h5 : ((5 : ConvexMeasureNs174) : ℚ) = 5 := map_ofNat ConvexMeasureNs174.subtype 5
  refine ⟨⟨5, ⟨_, hm⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [h5]

theorem core_arithmetic_prop_of_prime_lem_32 : IsUnit (2 : ConvexMeasureNs174) := by
  simpa using ideal_prime_eq_lem_46 2 (by norm_num)

theorem linear_recurrence_eq_lem_616 : IsUnit (46128 : ConvexMeasureNs174) := by
  simpa using ideal_prime_eq_lem_46 46128 (by norm_num)

def A : ConvexMeasureNs174[X] := 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5

def B : ConvexMeasureNs174[X] := 5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1

theorem deriv_eq_lem_540 (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 : R[X]) = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem deriv_eq_lem_338 (R : Type) [CommRing R] :
    derivative (5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1 : R[X]) = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem deriv_eq_lem_710 : derivative A = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := deriv_eq_lem_540 _

theorem deriv_nat_deg_eq_lem_22 : derivative B = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := deriv_eq_lem_338 _

theorem deg_nat_deg_eq_lem_20 : A.natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem linear_recurrence_eq_lem_492 : A.Monic := by
  simp only [A]
  monicity!

theorem poly_deriv_eq_lem_90 : A.reverse = B := by
  rw [Polynomial.reverse, deg_nat_deg_eq_lem_20, A, B]
  simp only [← C_ofNat, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial,
    reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

theorem deriv_eq_lem_548 : (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗) * A +
    (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189) * derivative A = 46128 * 𝐗 := by
  rw [deriv_eq_lem_710, A]
  ring

theorem deriv_eq_lem_864 : (-189000 * 𝐗 ^ 6 - 21850 * 𝐗 ^ 4 - 4990 * 𝐗 ^ 2 + 46128) * B +
    (23625 * 𝐗 ^ 7 + 1550 * 𝐗 ^ 5 + 310 * 𝐗 ^ 3 - 23563 * 𝐗) * derivative B = 46128 := by
  rw [deriv_nat_deg_eq_lem_22, B]
  ring

theorem coprime_prop_lem_40 {R : Type*} [CommRing R] {f g u v w : R} (hw : IsUnit w)
    (h : u * f + v * g = w) : IsCoprime f g := by
  obtain ⟨w', hw'⟩ := hw.exists_left_inv
  exact ⟨w' * u, w' * v, by rw [← hw', ← h]; ring⟩

theorem deriv_coprime_eq_lem : IsUnit (46128 : ConvexMeasureNs174[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr linear_recurrence_eq_lem_616

theorem deriv_coprime_eq_lem_2 : IsCoprime B (derivative B) := coprime_prop_lem_40 deriv_coprime_eq_lem deriv_eq_lem_864

theorem separable_eq_lem_10 : A.map ConvexMeasureNs174.subtype = 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 := by
  simp [A]

theorem poly_separable_eq_lem : (A.map ConvexMeasureNs174.subtype).Separable := by
  rw [Polynomial.Separable, separable_eq_lem_10]
  refine coprime_prop_lem_40 (u := -1512 * 𝐗 ^ 6 + 590 * 𝐗 ^ 4 + 6050 * 𝐗 ^ 2 + 46128)
    (v := 189 * 𝐗 ^ 7 - 310 * 𝐗 ^ 5 - 1550 * 𝐗 ^ 3 - 7939 * 𝐗) (w := 230640)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [deriv_eq_lem_540]
  ring

theorem schemes_curves_prop_of_coeff_lem (p : ConvexMeasureNs174[X]) (n : ℕ) (hn : IsUnit (p.coeff n))
    (hp : Squarefree (p.map ConvexMeasureNs174.subtype)) : Squarefree p := by
  intro b hb
  have hinj : Function.Injective ConvexMeasureNs174.subtype := Subtype.val_injective
  have h1 : IsUnit (b.map ConvexMeasureNs174.subtype) := by
    apply hp
    simpa [Polynomial.map_mul] using Polynomial.map_dvd ConvexMeasureNs174.subtype hb
  have h2 : b.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hinj]
    exact natDegree_eq_zero_of_isUnit h1
  rw [eq_C_of_natDegree_eq_zero h2] at hb ⊢
  rw [← C_mul, C_dvd_iff_dvd_coeff] at hb
  exact isUnit_C.mpr (isUnit_of_mul_isUnit_left (isUnit_of_dvd_unit (hb n) hn))

theorem coeff_eq_lem_882 : A.coeff 8 = 1 := by
  have := linear_recurrence_eq_lem_492
  rw [Monic, leadingCoeff, deg_nat_deg_eq_lem_20] at this
  exact this

theorem coeff_eq_lem_1026 : B.coeff 0 = 1 := by
  rw [← poly_deriv_eq_lem_90, coeff_zero_reverse]
  exact linear_recurrence_eq_lem_492

theorem coeff_eq_zero_lem_140 : A.coeff 0 = 5 := by
  simp [A, coeff_X_pow]

theorem ideal_deriv_coeff_eq_zero_lem : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem mvpoly_poly_mem_lem_184 : (𝐗 : ConvexMeasureNs174[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := deriv_coprime_eq_lem.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗),
    w * (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, deriv_eq_lem_548, ← mul_assoc, hw, one_mul]

theorem discr_log_prime_le_lem : Algebra.FormallyUnramified ConvexMeasureNs174 (ConvexMeasureNs174[X] ⧸ Ideal.span {A, derivative A}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId ConvexMeasureNs174 _) ?_
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (p.coeff 0) - p).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ mvpoly_poly_mem_lem_184

theorem InjMvpolyPolyStruct (k : Type) [Field k] [Algebra ConvexMeasureNs174 k] (c : k) (ha : aeval c A = 0)
    (hd : aeval c (derivative A) = 0) : c = 0 := by
  have h := congrArg (aeval c) deriv_eq_lem_548
  simp only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] at h
  have hu : IsUnit (aeval c (46128 : ConvexMeasureNs174[X])) := deriv_coprime_eq_lem.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end SchemesCurvesNs424

theorem SchemesCurvesNs424 : IsSchemesCurvesEqPred312 := by
  refine ⟨SchemesCurvesNs424.ConvexMeasureNs174, inferInstance, SchemesCurvesNs424.A, SchemesCurvesNs424.core_arithmetic_exists_lem_6, SchemesCurvesNs424.core_arithmetic_prop_of_prime_lem_32, SchemesCurvesNs424.linear_recurrence_eq_lem_492,
    SchemesCurvesNs424.deg_nat_deg_eq_lem_20, SchemesCurvesNs424.poly_separable_eq_lem.squarefree,
    SchemesCurvesNs424.schemes_curves_prop_of_coeff_lem _ 8 (by rw [SchemesCurvesNs424.coeff_eq_lem_882]; exact isUnit_one)
      SchemesCurvesNs424.poly_separable_eq_lem.squarefree, ?_, SchemesCurvesNs424.discr_log_prime_le_lem, ?_, SchemesCurvesNs424.InjMvpolyPolyStruct, ?_, ?_⟩
  · rw [SchemesCurvesNs424.poly_deriv_eq_lem_90]
    exact (Polynomial.Separable.squarefree SchemesCurvesNs424.deriv_coprime_eq_lem_2)
  · rw [SchemesCurvesNs424.poly_deriv_eq_lem_90]
    exact SchemesCurvesNs424.deriv_coprime_eq_lem_2
  · rw [SchemesCurvesNs424.coeff_eq_zero_lem_140]
    exact SchemesCurvesNs424.schemes_curves_eq_lem_562
  · rw [SchemesCurvesNs424.ideal_deriv_coeff_eq_zero_lem]
    exact not_isUnit_zero

end Arithmetic2.Parshin.ConvexMeasureNs34
