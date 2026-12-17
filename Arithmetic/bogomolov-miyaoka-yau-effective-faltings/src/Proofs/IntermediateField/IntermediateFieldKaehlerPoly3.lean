import Proofs.Scheme.SchemeIntermediateFieldDerivation6

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs112

open AuxNs2369 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace AuxNs2977

local notation "𝐗" => Polynomial.X

theorem ideal_lem_23 : (Ideal.span {(5 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr (by norm_num))

theorem ideal_ne_lem_6 : Ideal.span {(5 : ℤ)} ≠ ⊥ := by
  simp

def aux_sym_3314 : IsDedekindDomain.HeightOneSpectrum ℤ :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime (Ideal.prime_of_isPrime ideal_ne_lem_6 ideal_lem_23)

def AuxNs800 : ValuationSubring ℚ := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime ℚ aux_sym_3314

theorem ideal_eq_lem_59 : aux_sym_3314.asIdeal = Ideal.span {(5 : ℤ)} :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime_asIdeal _

instance localization_lem_3 : IsLocalization.AtPrime AuxNs800 aux_sym_3314.asIdeal := by
  open IsDedekindDomain.HeightOneSpectrum in
  exact instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
    (K := ℚ) aux_sym_3314

instance aux_lem_6978 : IsDiscreteValuationRing AuxNs800 :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (ideal_eq_lem_59 ▸ ideal_ne_lem_6) AuxNs800

theorem alg_hom_lem_199 (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : IsUnit (algebraMap ℤ AuxNs800 n) :=
  (IsLocalization.AtPrime.isUnit_to_map_iff AuxNs800 aux_sym_3314.asIdeal n).mpr
    (by simpa [Ideal.primeCompl, ideal_eq_lem_59, Ideal.mem_span_singleton] using h)

theorem aux_lem_4803 : ¬ IsUnit (5 : AuxNs800) := by
  have := (IsLocalization.AtPrime.isUnit_to_map_iff AuxNs800 aux_sym_3314.asIdeal 5).not.mpr
    (by simp [Ideal.primeCompl, ideal_eq_lem_59])
  simpa using this

theorem aux_lem_149 : AuxNs800 ≠ ⊤ := by
  intro h
  apply aux_lem_4803
  have hm : ((5 : ℚ))⁻¹ ∈ AuxNs800 := h ▸ ValuationSubring.mem_top _
  have h5 : ((5 : AuxNs800) : ℚ) = 5 := map_ofNat AuxNs800.subtype 5
  refine ⟨⟨5, ⟨_, hm⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [h5]

theorem aux_sym_2710 : IsUnit (2 : AuxNs800) := by
  simpa using alg_hom_lem_199 2 (by norm_num)

theorem aux_lem_20164 : IsUnit (46128 : AuxNs800) := by
  simpa using alg_hom_lem_199 46128 (by norm_num)

def A : AuxNs800[X] := 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5

def B : AuxNs800[X] := 5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1

theorem poly_eq_lem_122 (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 : R[X]) = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem poly_eq_lem_70 (R : Type) [CommRing R] :
    derivative (5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1 : R[X]) = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem aux_eq_lem_12835 : derivative A = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := poly_eq_lem_122 _

theorem aux_eq_lem_12953 : derivative B = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := poly_eq_lem_70 _

theorem poly_eq_lem_157 : A.natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem poly_lem_81 : A.Monic := by
  simp only [A]
  monicity!

theorem aux_eq_lem_12191 : A.reverse = B := by
  rw [Polynomial.reverse, poly_eq_lem_157, A, B]
  simp only [← C_ofNat, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial,
    reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

theorem aux_eq_lem_10053 : (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗) * A +
    (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189) * derivative A = 46128 * 𝐗 := by
  rw [aux_eq_lem_12835, A]
  ring

theorem aux_eq_lem_16415 : (-189000 * 𝐗 ^ 6 - 21850 * 𝐗 ^ 4 - 4990 * 𝐗 ^ 2 + 46128) * B +
    (23625 * 𝐗 ^ 7 + 1550 * 𝐗 ^ 5 + 310 * 𝐗 ^ 3 - 23563 * 𝐗) * derivative B = 46128 := by
  rw [aux_eq_lem_12953, B]
  ring

theorem aux_lem_31775 {R : Type*} [CommRing R] {f g u v w : R} (hw : IsUnit w)
    (h : u * f + v * g = w) : IsCoprime f g := by
  obtain ⟨w', hw'⟩ := hw.exists_left_inv
  exact ⟨w' * u, w' * v, by rw [← hw', ← h]; ring⟩

theorem poly_lem_78 : IsUnit (46128 : AuxNs800[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr aux_lem_20164

theorem aux_lem_27784 : IsCoprime B (derivative B) := aux_lem_31775 poly_lem_78 aux_eq_lem_16415

theorem aux_eq_lem_7535 : A.map AuxNs800.subtype = 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 := by
  simp [A]

theorem aux_lem_18865 : (A.map AuxNs800.subtype).Separable := by
  rw [Polynomial.Separable, aux_eq_lem_7535]
  refine aux_lem_31775 (u := -1512 * 𝐗 ^ 6 + 590 * 𝐗 ^ 4 + 6050 * 𝐗 ^ 2 + 46128)
    (v := 189 * 𝐗 ^ 7 - 310 * 𝐗 ^ 5 - 1550 * 𝐗 ^ 3 - 7939 * 𝐗) (w := 230640)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [poly_eq_lem_122]
  ring

theorem of_poly_coeff_lem_4 (p : AuxNs800[X]) (n : ℕ) (hn : IsUnit (p.coeff n))
    (hp : Squarefree (p.map AuxNs800.subtype)) : Squarefree p := by
  intro b hb
  have hinj : Function.Injective AuxNs800.subtype := Subtype.val_injective
  have h1 : IsUnit (b.map AuxNs800.subtype) := by
    apply hp
    simpa [Polynomial.map_mul] using Polynomial.map_dvd AuxNs800.subtype hb
  have h2 : b.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hinj]
    exact natDegree_eq_zero_of_isUnit h1
  rw [eq_C_of_natDegree_eq_zero h2] at hb ⊢
  rw [← C_mul, C_dvd_iff_dvd_coeff] at hb
  exact isUnit_C.mpr (isUnit_of_mul_isUnit_left (isUnit_of_dvd_unit (hb n) hn))

theorem coeff_eq_lem_173 : A.coeff 8 = 1 := by
  have := poly_lem_81
  rw [Monic, leadingCoeff, poly_eq_lem_157] at this
  exact this

theorem coeff_eq_lem_196 : B.coeff 0 = 1 := by
  rw [← aux_eq_lem_12191, coeff_zero_reverse]
  exact poly_lem_81

theorem coeff_eq_lem_81 : A.coeff 0 = 5 := by
  simp [A, coeff_X_pow]

theorem coeff_eq_zero_lem_51 : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem aux_mem_lem_1690 : (𝐗 : AuxNs800[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := poly_lem_78.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗),
    w * (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, aux_eq_lem_10053, ← mul_assoc, hw, one_mul]

theorem aux_sym_6812 : Algebra.FormallyUnramified AuxNs800 (AuxNs800[X] ⧸ Ideal.span {A, derivative A}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId AuxNs800 _) ?_
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (p.coeff 0) - p).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ aux_mem_lem_1690

theorem aux_decl_388 (k : Type) [Field k] [Algebra AuxNs800 k] (c : k) (ha : aeval c A = 0)
    (hd : aeval c (derivative A) = 0) : c = 0 := by
  have h := congrArg (aeval c) aux_eq_lem_10053
  simp only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] at h
  have hu : IsUnit (aeval c (46128 : AuxNs800[X])) := poly_lem_78.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end AuxNs2977

theorem AuxNs2977 : auxDef_10395 := by
  refine ⟨AuxNs2977.AuxNs800, inferInstance, AuxNs2977.A, AuxNs2977.aux_lem_149, AuxNs2977.aux_sym_2710, AuxNs2977.poly_lem_81,
    AuxNs2977.poly_eq_lem_157, AuxNs2977.aux_lem_18865.squarefree,
    AuxNs2977.of_poly_coeff_lem_4 _ 8 (by rw [AuxNs2977.coeff_eq_lem_173]; exact isUnit_one)
      AuxNs2977.aux_lem_18865.squarefree, ?_, AuxNs2977.aux_sym_6812, ?_, AuxNs2977.aux_decl_388, ?_, ?_⟩
  · rw [AuxNs2977.aux_eq_lem_12191]
    exact (Polynomial.Separable.squarefree AuxNs2977.aux_lem_27784)
  · rw [AuxNs2977.aux_eq_lem_12191]
    exact AuxNs2977.aux_lem_27784
  · rw [AuxNs2977.coeff_eq_lem_81]
    exact AuxNs2977.aux_lem_4803
  · rw [AuxNs2977.coeff_eq_zero_lem_51]
    exact not_isUnit_zero

end aux_sym_5167.AuxNs6225.AuxNs112
