module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinear1596

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904.SchemesCurvesRationalNs
open MvPolynomial Arithmetic2.ArtinGaloisNs1256

def computable_eq_lem_464 (A : Type*) [CommRing A] : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)

theorem schemes_curves_eq_lem_3240 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (computable_eq_lem_464 A).map f = computable_eq_lem_464 B := by
  ext x
  simp only [computable_eq_lem_464, Submonoid.mem_map]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n, hn, by simp⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, ⟨n, hn, rfl⟩, by simp⟩

theorem schemes_curves_prop_of_inj_lem_20 {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
    (hinj : Function.Injective (algebraMap A T)) (hunit : ∀ n : ℤ, n ≠ 0 → IsUnit (n : T))
    (hsurj : ∀ x : T, ∃ (p : A) (n : ℤ), n ≠ 0 ∧ x * n = algebraMap A T p) :
    IsLocalization (computable_eq_lem_464 A) T := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, hn, rfl⟩
    simpa using hunit n (nonZeroDivisors.ne_zero hn)
  · intro x
    obtain ⟨p, n, hn, h⟩ := hsurj x
    exact ⟨(p, ⟨(n : A), n, mem_nonZeroDivisors_of_ne_zero hn, by simp⟩), by simpa using h⟩
  · intro x y h
    exact ⟨1, by simpa using hinj h⟩

theorem schemes_curves_eq_of_mvpoly_poly_lem_170 {ι T : Type*} [CommRing T] {f f' : MvPolynomial ι ℤ →+* T}
    (h : ∀ i, f (X i) = f' (X i)) : f = f' :=
  MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n) h

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {ι T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (x : ι → T)
    (p : MvPolynomial ι ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section
variable {K σ ι : Type} [Field K]

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {S : Type} [SetLike S K] [SubringClass S K] (T : S) {v : σ → K} (h : ∀ s, v s ∈ T)
    (p : MvPolynomial σ ℤ) : aeval v p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (h s)

theorem mvpoly_poly_exists_lem_48 [CharZero K] (w : ι → K) {q : K} (hq : q ∈ matrixLinearDef_1596 w) :
    ∃ (p : MvPolynomial ι ℤ) (n : ℤ), n ≠ 0 ∧ q * n = aeval w p := by
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, 1, one_ne_zero, by simp⟩
  | algebraMap r =>
    refine ⟨C r.num, r.den, by exact_mod_cast r.den_ne_zero, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast]
    push_cast
    rw [Rat.cast_def]
    field_simp
  | add x y _ _ hx hy =>
    obtain ⟨p, n, hn, h⟩ := hx
    obtain ⟨p', n', hn', h'⟩ := hy
    refine ⟨p * C n' + p' * C n, n * n', mul_ne_zero hn hn', ?_⟩
    simp only [map_add, map_mul, eq_intCast, map_intCast, ← h, ← h']
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, n, hn, h⟩ := hx
    obtain ⟨p', n', hn', h'⟩ := hy
    refine ⟨p * p', n * n', mul_ne_zero hn hn', ?_⟩
    rw [map_mul, ← h, ← h']
    push_cast
    ring

theorem schemes_curves_mem_lem_374 (w : ι → K) (a : ℤ) : (a : K)⁻¹ ∈ mvpolyPolyIdealDef_44 a.natAbs w := by
  have h1 : ((a.natAbs : ℕ) : K)⁻¹ ∈ mvpolyPolyIdealDef_44 a.natAbs w := Subring.subset_closure (Set.mem_insert _ _)
  rcases Int.natAbs_eq a with h | h
  · have : (a : K) = ((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this]
    exact h1
  · have : (a : K) = -((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this, inv_neg]
    exact neg_mem h1

theorem mvpoly_poly_exists_lem_196 (w : ι → K) (a : ℤ) {r : K} (hr : r ∈ mvpolyPolyIdealDef_44 a.natAbs w) :
    ∃ (p : MvPolynomial ι ℤ) (k : ℕ), r * (a : K) ^ k = aeval w p := by
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · refine ⟨C (a.natAbs : ℤ), 2, ?_⟩
      have hsq : (a : K) ^ 2 = ((a.natAbs : ℕ) : K) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]
      rw [aeval_C, algebraMap_int_eq, eq_intCast, hsq, Int.cast_natCast]
      by_cases h0 : ((a.natAbs : ℕ) : K) = 0
      · simp [h0]
      · field_simp
    · exact ⟨X i, 0, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨1, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * C (a ^ k') + p' * C (a ^ k), k + k', ?_⟩
    simp only [map_add, map_mul, map_pow, eq_intCast, map_intCast, ← h, ← h']
    ring
  | neg x _ hx =>
    obtain ⟨p, k, h⟩ := hx
    exact ⟨-p, k, by rw [map_neg, ← h]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * p', k + k', ?_⟩
    rw [map_mul, ← h, ← h']
    ring

theorem polynomial_rings_le_lem_376 [CharZero K] (w : ι → K) (n : ℕ) : mvpolyPolyIdealDef_44 n w ≤ (matrixLinearDef_1596 w).toSubring := by
  refine Subring.closure_le.2 ?_
  rintro x (rfl | ⟨i, rfl⟩)
  · have : ((n : K))⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [this]
    exact (matrixLinearDef_1596 w).algebraMap_mem _
  · exact Algebra.subset_adjoin ⟨i, rfl⟩

end

section MatrixLinearNs708
variable {K σ ι : Type} [Field K] (v : σ → K) (e : ι → σ)

abbrev complex_analytic_eq_lem_98 (t : MvPolynomial σ ℤ) : Option σ → K := fun o => o.elim (aeval v t)⁻¹ v

abbrev mvpolyPolyMvpolyDef_370 (t : MvPolynomial σ ℤ) (n : ℕ) : Subalgebra (mvpolyPolyIdealDef_44 n (v ∘ e)) K :=
  Algebra.adjoin (mvpolyPolyIdealDef_44 n (v ∘ e)) (Set.range (complex_analytic_eq_lem_98 v t))

variable (t : MvPolynomial σ ℤ)

theorem mvpoly_poly_mem_lem_74 (n : ℕ) (s : σ) : v s ∈ mvpolyPolyMvpolyDef_370 v e t n :=
  Algebra.subset_adjoin ⟨some s, rfl⟩

theorem schemes_curves_mem_of_mvpoly_poly_lem_24 (n : ℕ) (p : MvPolynomial σ ℤ) : aeval v p ∈ mvpolyPolyMvpolyDef_370 v e t n :=
  artin_galois_mem_of_mvpoly_poly_lem_90 _ (mvpoly_poly_mem_lem_74 v e t n) p

theorem mvpoly_poly_exists_lem_36 (n : ℕ) {r : K} (hr : r ∈ mvpolyPolyIdealDef_44 n (v ∘ e)) : r ∈ mvpolyPolyMvpolyDef_370 v e t n :=
  (mvpolyPolyMvpolyDef_370 v e t n).algebraMap_mem (⟨r, hr⟩ : mvpolyPolyIdealDef_44 n (v ∘ e))

theorem mvpoly_poly_exists_lem_112 (a : ℤ) (hu : aeval v t ≠ 0) {b : K} (hb : b ∈ mvpolyPolyMvpolyDef_370 v e t a.natAbs) :
    ∃ (p : MvPolynomial σ ℤ) (k : ℕ), b * ((a : K) * aeval v t) ^ k = aeval v p := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨o, rfl⟩ := hx
    cases o with
    | none =>
      refine ⟨C a, 1, ?_⟩
      simp only [complex_analytic_eq_lem_98, Option.elim_none, pow_one, eq_intCast, map_intCast]
      field_simp
    | some s => exact ⟨X s, 0, by simp⟩
  | algebraMap r =>
    obtain ⟨q, k, h⟩ := mvpoly_poly_exists_lem_196 (v ∘ e) a r.2
    refine ⟨rename e q * t ^ k, k, ?_⟩
    change (r : K) * _ = _
    rw [map_mul, map_pow, aeval_rename, ← h, mul_pow]
    ring
  | add x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * (C a * t) ^ k' + p' * (C a * t) ^ k, k + k', ?_⟩
    simp only [map_add, map_mul, map_pow, eq_intCast, map_intCast, ← h, ← h']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * p', k + k', ?_⟩
    rw [map_mul, ← h, ← h']
    ring

variable (I : Ideal (MvPolynomial σ ℤ)) (hI : ∀ p, p ∈ I ↔ aeval v p = 0)

def mvpolyPolyIdealDef_68 : MvPolynomial σ ℤ ⧸ I →+* K :=
  Ideal.Quotient.lift I (aeval v).toRingHom fun p hp => (hI p).1 hp

theorem ideal_inj_eq_of_mvpoly_poly_lem (p : MvPolynomial σ ℤ) : mvpolyPolyIdealDef_68 v I hI (Ideal.Quotient.mk I p) = aeval v p := by
  simp [mvpolyPolyIdealDef_68]

theorem inj_eq_lem_96 : Function.Injective (mvpolyPolyIdealDef_68 v I hI) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [ideal_inj_eq_of_mvpoly_poly_lem] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((hI p).2 hx)

include hI in
theorem polynomial_rings_prop_lem_1754 [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    ∃ φ : Localization.Away (Ideal.Quotient.mk I (C a * t)) ≃+* mvpolyPolyMvpolyDef_370 v e t a.natAbs,
      ∀ p, (φ (algebraMap _ _ (Ideal.Quotient.mk I p)) : K) = aeval v p := by
  have hmem : ∀ x, mvpolyPolyIdealDef_68 v I hI x ∈ mvpolyPolyMvpolyDef_370 v e t a.natAbs := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [ideal_inj_eq_of_mvpoly_poly_lem]
    exact schemes_curves_mem_of_mvpoly_poly_lem_24 v e t _ p
  let ψ : MvPolynomial σ ℤ ⧸ I →+* mvpolyPolyMvpolyDef_370 v e t a.natAbs := (mvpolyPolyIdealDef_68 v I hI).codRestrict _ hmem
  have hψ : ∀ p, (ψ (Ideal.Quotient.mk I p) : K) = aeval v p := fun p => ideal_inj_eq_of_mvpoly_poly_lem v I hI p
  let _ : Algebra (MvPolynomial σ ℤ ⧸ I) (mvpolyPolyMvpolyDef_370 v e t a.natAbs) := ψ.toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have hloc : IsLocalization (Submonoid.powers (Ideal.Quotient.mk I (C a * t))) (mvpolyPolyMvpolyDef_370 v e t a.natAbs) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (ψ (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹ * (aeval v t)⁻¹, mul_mem
        (mvpoly_poly_exists_lem_36 v e t _ (schemes_curves_mem_lem_374 _ a)) (Algebra.subset_adjoin ⟨none, rfl⟩)⟩,
        Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, hψ, map_mul, eq_intCast, map_intCast]
      push_cast
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := mvpoly_poly_exists_lem_112 v e t a hu x.2
      refine ⟨(Ideal.Quotient.mk I p, ⟨Ideal.Quotient.mk I (C a * t) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (ψ (Ideal.Quotient.mk I (C a * t) ^ k) : K) = ψ (Ideal.Quotient.mk I p)
      rw [map_pow, Subalgebra.coe_pow, hψ, hψ, ← h]
      simp
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      exact inj_eq_lem_96 v I hI (congrArg Subtype.val h)
  refine ⟨(IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I (C a * t)))
    (Localization.Away (Ideal.Quotient.mk I (C a * t))) (mvpolyPolyMvpolyDef_370 v e t a.natAbs)).toRingEquiv, fun p => ?_⟩
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
  exact hψ p

def mvpolyPolyDef_374 (n : ℕ) : MvPolynomial ι ℤ →+* mvpolyPolyMvpolyDef_370 v e t n :=
  (aeval fun i => (⟨v (e i), mvpoly_poly_mem_lem_74 v e t n (e i)⟩ : mvpolyPolyMvpolyDef_370 v e t n)).toRingHom

theorem mvpoly_poly_ideal_iff_lem_18 (n : ℕ) (p : MvPolynomial ι ℤ) : (mvpolyPolyDef_374 v e t n p : K) = aeval (v ∘ e) p :=
  polynomial_rings_eq_of_mvpoly_poly_lem_142 (mvpolyPolyMvpolyDef_370 v e t n).val.toRingHom _ p

include hI in
theorem mvpoly_poly_ideal_iff_lem_28 [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale ↔
      (mvpolyPolyDef_374 v e t a.natAbs).Etale := by
  obtain ⟨φ, hφ⟩ := polynomial_rings_prop_lem_1754 v e t I hI a ha hu
  set Φ := (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom with hΦ
  have h : φ.toRingHom.comp Φ = mvpolyPolyDef_374 v e t a.natAbs := by
    refine schemes_curves_eq_of_mvpoly_poly_lem_170 fun i => Subtype.ext ?_
    rw [mvpoly_poly_ideal_iff_lem_18]
    simp [Φ, hφ]
  constructor
  · intro hE
    rw [← h]
    exact RingHom.Etale.respectsIso.1 Φ φ hE
  · intro hE
    have h' : Φ = φ.symm.toRingHom.comp (φ.toRingHom.comp Φ) := RingHom.ext fun x => by simp
    rw [h', h]
    exact RingHom.Etale.respectsIso.1 _ φ.symm hE

theorem mvpoly_poly_inj_prop_lem_14 (n : ℕ) (hE : (mvpolyPolyDef_374 v e t n).Etale) :
    Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K) := by
  let _ : Algebra (MvPolynomial ι ℤ) (mvpolyPolyMvpolyDef_370 v e t n) := (mvpolyPolyDef_374 v e t n).toAlgebra
  have : Algebra.Etale (MvPolynomial ι ℤ) (mvpolyPolyMvpolyDef_370 v e t n) := RingHom.etale_algebraMap.1 hE
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra coeff_ne_zero_of_val_lem
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := mvpolyPolyMvpolyDef_370 v e t n)
    (mem_nonZeroDivisors_of_ne_zero coeff_ne_zero_of_val_lem)
  have h1 : p • (1 : mvpolyPolyMvpolyDef_370 v e t n) = p • (0 : mvpolyPolyMvpolyDef_370 v e t n) := by
    rw [smul_zero, Algebra.smul_def, mul_one]
    apply Subtype.ext
    change (mvpolyPolyDef_374 v e t n p : K) = 0
    rw [mvpoly_poly_ideal_iff_lem_18]
    exact hp
  exact one_ne_zero (hreg h1)

def mvpolyPolyDef_806 (n : ℕ) : MvPolynomial ι ℤ →+* mvpolyPolyIdealDef_44 n (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩ :
    mvpolyPolyIdealDef_44 n (v ∘ e))).toRingHom

theorem mvpoly_poly_inj_ne_zero_lem (n : ℕ) (p : MvPolynomial ι ℤ) : (mvpolyPolyDef_806 v e n p : K) = aeval (v ∘ e) p :=
  polynomial_rings_eq_of_mvpoly_poly_lem_142 (mvpolyPolyIdealDef_44 n (v ∘ e)).subtype _ p

theorem schemes_curves_prop_of_mvpoly_poly_lem_72 [CharZero K] (a : ℤ) (ha : a ≠ 0)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    (mvpolyPolyDef_806 v e a.natAbs).Etale := by
  let _ : Algebra (MvPolynomial ι ℤ) (mvpolyPolyIdealDef_44 a.natAbs (v ∘ e)) := (mvpolyPolyDef_806 v e a.natAbs).toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have : IsLocalization.Away (C a : MvPolynomial ι ℤ) (mvpolyPolyIdealDef_44 a.natAbs (v ∘ e)) := by
    rw [IsLocalization.Away, isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (mvpolyPolyDef_806 v e a.natAbs (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, schemes_curves_mem_lem_374 _ a⟩, Subtype.ext ?_⟩)
      change (mvpolyPolyDef_806 v e a.natAbs (C a) : K) * (a : K)⁻¹ = 1
      rw [mvpoly_poly_inj_ne_zero_lem, aeval_C, algebraMap_int_eq, eq_intCast]
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := mvpoly_poly_exists_lem_196 (v ∘ e) a x.2
      refine ⟨(p, ⟨C a ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (mvpolyPolyDef_806 v e a.natAbs (C a ^ k) : K) = mvpolyPolyDef_806 v e a.natAbs p
      rw [mvpoly_poly_inj_ne_zero_lem, mvpoly_poly_inj_ne_zero_lem, map_pow, aeval_C, algebraMap_int_eq, eq_intCast, h]
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      apply hinj
      have h' := congrArg Subtype.val h
      change (mvpolyPolyDef_806 v e a.natAbs x : K) = mvpolyPolyDef_806 v e a.natAbs y at h'
      rwa [mvpoly_poly_inj_ne_zero_lem, mvpoly_poly_inj_ne_zero_lem] at h'
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (C a))

end MatrixLinearNs708

section Rational
variable {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ) (t : MvPolynomial σ ℤ)

abbrev schemesCurvesDef_704 : Subalgebra (matrixLinearDef_1596 (v ∘ e)) K := Algebra.adjoin (matrixLinearDef_1596 (v ∘ e)) (Set.range (complex_analytic_eq_lem_98 v t))

theorem abs_exists_lem_78 (n : ℕ) {x : K} (hx : x ∈ mvpolyPolyMvpolyDef_370 v e t n) : x ∈ schemesCurvesDef_704 v e t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r => exact (schemesCurvesDef_704 v e t).algebraMap_mem (⟨r, polynomial_rings_le_lem_376 _ n r.2⟩ : matrixLinearDef_1596 (v ∘ e))
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem schemes_curves_ne_zero_lem_6 (n : ℕ) {b : K} (hb : b ∈ schemesCurvesDef_704 v e t) :
    ∃ c ∈ mvpolyPolyMvpolyDef_370 v e t n, ∃ m : ℤ, m ≠ 0 ∧ b * m = c := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact ⟨x, Algebra.subset_adjoin hx, 1, one_ne_zero, by simp⟩
  | algebraMap q =>
    obtain ⟨p, m, hm, h⟩ := mvpoly_poly_exists_lem_48 (v ∘ e) q.2
    exact ⟨aeval (v ∘ e) p, artin_galois_mem_of_mvpoly_poly_lem_90 _ (fun i => mvpoly_poly_mem_lem_74 v e t n (e i)) p, m, hm, h⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, m, hm, h⟩ := hx
    obtain ⟨c', hc', m', hm', h'⟩ := hy
    refine ⟨c * m' + c' * m, add_mem (mul_mem hc (intCast_mem _ _)) (mul_mem hc' (intCast_mem _ _)), m * m',
      mul_ne_zero hm hm', ?_⟩
    rw [← h, ← h']
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, m, hm, h⟩ := hx
    obtain ⟨c', hc', m', hm', h'⟩ := hy
    refine ⟨c * c', mul_mem hc hc', m * m', mul_ne_zero hm hm', ?_⟩
    rw [← h, ← h']
    push_cast
    ring

theorem zmod_ne_zero_of_coeff_lem {S : Type} [SetLike S K] [SubringClass S K] (T : S) (h : ∀ n : ℤ, (n : K)⁻¹ ∈ T)
    (n : ℤ) (hn : n ≠ 0) : IsUnit (n : T) :=
  isUnit_iff_exists_inv.2 ⟨⟨(n : K)⁻¹, h n⟩, Subtype.ext (by
    push_cast
    exact mul_inv_cancel₀ (Int.cast_ne_zero.2 hn))⟩

theorem schemes_curves_mem_lem_322 (n : ℤ) : (n : K)⁻¹ ∈ matrixLinearDef_1596 (v ∘ e) := by
  have : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
  rw [this]
  exact (matrixLinearDef_1596 (v ∘ e)).algebraMap_mem _

theorem mvpoly_poly_mem_lem_180 (n : ℤ) : (n : K)⁻¹ ∈ schemesCurvesDef_704 v e t :=
  (schemesCurvesDef_704 v e t).algebraMap_mem (⟨_, schemes_curves_mem_lem_322 v e n⟩ : matrixLinearDef_1596 (v ∘ e))

def mvpolyPolyDef_1376 : MvPolynomial ι ℤ →+* matrixLinearDef_1596 (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : matrixLinearDef_1596 (v ∘ e))).toRingHom

theorem schemes_curves_eq_of_mvpoly_poly_lem_102 (p : MvPolynomial ι ℤ) : (mvpolyPolyDef_1376 v e p : K) = aeval (v ∘ e) p :=
  polynomial_rings_eq_of_mvpoly_poly_lem_142 (matrixLinearDef_1596 (v ∘ e)).val.toRingHom _ p

def schemesCurvesDef_500 (n : ℕ) : mvpolyPolyMvpolyDef_370 v e t n →+* schemesCurvesDef_704 v e t :=
  (mvpolyPolyMvpolyDef_370 v e t n).val.toRingHom.codRestrict (schemesCurvesDef_704 v e t) fun x => abs_exists_lem_78 v e t n x.2

def schemesCurvesDef_868 (n : ℕ) : mvpolyPolyIdealDef_44 n (v ∘ e) →+* matrixLinearDef_1596 (v ∘ e) :=
  (mvpolyPolyIdealDef_44 n (v ∘ e)).subtype.codRestrict (matrixLinearDef_1596 (v ∘ e)) fun x => polynomial_rings_le_lem_376 _ n x.2

theorem schemes_curves_eq_lem_3216 (n : ℕ) (x : mvpolyPolyMvpolyDef_370 v e t n) : (schemesCurvesDef_500 v e t n x : K) = x := by
  rw [schemesCurvesDef_500, RingHom.codRestrict_apply]
  rfl

theorem schemes_curves_eq_lem_540 (n : ℕ) (x : mvpolyPolyIdealDef_44 n (v ∘ e)) : (schemesCurvesDef_868 v e n x : K) = x := by
  rw [schemesCurvesDef_868, RingHom.codRestrict_apply]
  rfl

theorem schemes_curves_eq_lem_1830 (q : matrixLinearDef_1596 (v ∘ e)) :
    ((algebraMap (matrixLinearDef_1596 (v ∘ e)) (schemesCurvesDef_704 v e t) q : schemesCurvesDef_704 v e t) : K) = q := by
  rw [Subalgebra.coe_algebraMap]
  rfl

omit [CharZero K] in
theorem schemes_curves_eq_lem_978 (n : ℕ) (r : mvpolyPolyIdealDef_44 n (v ∘ e)) :
    ((algebraMap (mvpolyPolyIdealDef_44 n (v ∘ e)) (mvpolyPolyMvpolyDef_370 v e t n) r : mvpolyPolyMvpolyDef_370 v e t n) : K) = r := by
  rw [Subalgebra.coe_algebraMap]
  rfl

@[instance_reducible] def mvpolyPolyDef_522 (n : ℕ) : Algebra (MvPolynomial ι ℤ) (mvpolyPolyMvpolyDef_370 v e t n) :=
  (mvpolyPolyDef_374 v e t n).toAlgebra
@[instance_reducible] def mvpolyPolyDef_352 : Algebra (MvPolynomial ι ℤ) (matrixLinearDef_1596 (v ∘ e)) := (mvpolyPolyDef_1376 v e).toAlgebra
@[instance_reducible] def mvpolyPolyDef_916 (n : ℕ) : Algebra (mvpolyPolyMvpolyDef_370 v e t n) (schemesCurvesDef_704 v e t) :=
  (schemesCurvesDef_500 v e t n).toAlgebra
@[instance_reducible] def mvpolyPolyDef_70 : Algebra (MvPolynomial ι ℤ) (schemesCurvesDef_704 v e t) :=
  ((algebraMap (matrixLinearDef_1596 (v ∘ e)) (schemesCurvesDef_704 v e t)).comp (mvpolyPolyDef_1376 v e)).toAlgebra

@[instance_reducible] def schemesCurvesDef_808 (n : ℕ) : Algebra (mvpolyPolyIdealDef_44 n (v ∘ e)) (matrixLinearDef_1596 (v ∘ e)) :=
  (schemesCurvesDef_868 v e n).toAlgebra
@[instance_reducible] def schemesCurvesDef_288 (n : ℕ) : Algebra (mvpolyPolyIdealDef_44 n (v ∘ e)) (schemesCurvesDef_704 v e t) :=
  ((algebraMap (matrixLinearDef_1596 (v ∘ e)) (schemesCurvesDef_704 v e t)).comp (schemesCurvesDef_868 v e n)).toAlgebra

theorem schemes_curves_eq_lem_3756 (n : ℕ) (x : mvpolyPolyIdealDef_44 n (v ∘ e)) :
    @algebraMap _ _ _ _ (schemesCurvesDef_808 v e n) x = schemesCurvesDef_868 v e n x := rfl
theorem schemes_curves_eq_lem_2528 (n : ℕ) (x : mvpolyPolyIdealDef_44 n (v ∘ e)) :
    @algebraMap _ _ _ _ (schemesCurvesDef_288 v e t n) x =
      algebraMap (matrixLinearDef_1596 (v ∘ e)) (schemesCurvesDef_704 v e t) (schemesCurvesDef_868 v e n x) :=
  rfl
omit [CharZero K] in
theorem schemes_curves_eq_of_mvpoly_poly_lem_88 (n : ℕ) (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (mvpolyPolyDef_522 v e t n) p = mvpolyPolyDef_374 v e t n p := rfl
theorem schemes_curves_eq_of_mvpoly_poly_lem_54 (p : MvPolynomial ι ℤ) : @algebraMap _ _ _ _ (mvpolyPolyDef_352 v e) p = mvpolyPolyDef_1376 v e p := rfl
theorem schemes_curves_eq_lem_2324 (n : ℕ) (x : mvpolyPolyMvpolyDef_370 v e t n) :
    @algebraMap _ _ _ _ (mvpolyPolyDef_916 v e t n) x = schemesCurvesDef_500 v e t n x := rfl
theorem schemes_curves_eq_of_mvpoly_poly_lem_70 (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (mvpolyPolyDef_70 v e t) p = algebraMap (matrixLinearDef_1596 (v ∘ e)) (schemesCurvesDef_704 v e t) (mvpolyPolyDef_1376 v e p) := rfl

theorem schemes_curves_prop_of_mvpoly_poly_lem_136 (n : ℕ) (hE : (mvpolyPolyDef_374 v e t n).Etale)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    Algebra.FormallyEtale (matrixLinearDef_1596 (v ∘ e)) (schemesCurvesDef_704 v e t) := by
  let _ := mvpolyPolyDef_522 v e t n
  let _ := mvpolyPolyDef_352 v e
  let _ := mvpolyPolyDef_916 v e t n
  let _ := mvpolyPolyDef_70 v e t
  have : IsScalarTower (MvPolynomial ι ℤ) (matrixLinearDef_1596 (v ∘ e)) (schemesCurvesDef_704 v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (MvPolynomial ι ℤ) (mvpolyPolyMvpolyDef_370 v e t n) (schemesCurvesDef_704 v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [schemes_curves_eq_of_mvpoly_poly_lem_70, schemes_curves_eq_of_mvpoly_poly_lem_88, schemes_curves_eq_lem_2324]
      apply Subtype.ext
      rw [schemes_curves_eq_lem_1830, schemes_curves_eq_lem_3216, mvpoly_poly_ideal_iff_lem_18, schemes_curves_eq_of_mvpoly_poly_lem_102]
  have : Algebra.Etale (MvPolynomial ι ℤ) (mvpolyPolyMvpolyDef_370 v e t n) := RingHom.etale_algebraMap.1 hE
  have : IsLocalization (computable_eq_lem_464 (MvPolynomial ι ℤ)) (matrixLinearDef_1596 (v ∘ e)) := by
    refine schemes_curves_prop_of_inj_lem_20 (fun p q h => hinj ?_) (zmod_ne_zero_of_coeff_lem _ (schemes_curves_mem_lem_322 v e)) fun x => ?_
    · rw [schemes_curves_eq_of_mvpoly_poly_lem_54, schemes_curves_eq_of_mvpoly_poly_lem_54] at h
      have h' := congrArg Subtype.val h
      rwa [schemes_curves_eq_of_mvpoly_poly_lem_102, schemes_curves_eq_of_mvpoly_poly_lem_102] at h'
    · obtain ⟨p, m, hm, h⟩ := mvpoly_poly_exists_lem_48 (v ∘ e) x.2
      refine ⟨p, m, hm, ?_⟩
      rw [schemes_curves_eq_of_mvpoly_poly_lem_54]
      apply Subtype.ext
      rw [schemes_curves_eq_of_mvpoly_poly_lem_102, ← h]
      push_cast
      rfl
  have : IsLocalization ((computable_eq_lem_464 (MvPolynomial ι ℤ)).map (algebraMap (MvPolynomial ι ℤ) (mvpolyPolyMvpolyDef_370 v e t n)))
      (schemesCurvesDef_704 v e t) := by
    rw [schemes_curves_eq_lem_3240]
    refine schemes_curves_prop_of_inj_lem_20 (fun x y h => ?_) (zmod_ne_zero_of_coeff_lem _ (mvpoly_poly_mem_lem_180 v e t)) fun x => ?_
    · rw [schemes_curves_eq_lem_2324, schemes_curves_eq_lem_2324] at h
      have h' := congrArg Subtype.val h
      rw [schemes_curves_eq_lem_3216, schemes_curves_eq_lem_3216] at h'
      exact Subtype.ext h'
    · obtain ⟨c, hc, m, hm, h⟩ := schemes_curves_ne_zero_lem_6 v e t n x.2
      refine ⟨⟨c, hc⟩, m, hm, ?_⟩
      rw [schemes_curves_eq_lem_2324]
      apply Subtype.ext
      rw [schemes_curves_eq_lem_3216]
      push_cast
      exact h
  exact Algebra.FormallyEtale.localization_map (S := mvpolyPolyMvpolyDef_370 v e t n) (computable_eq_lem_464 (MvPolynomial ι ℤ))

theorem schemes_curves_prop_lem_252 (n : ℕ)
    [Algebra.FormallySmooth (mvpolyPolyIdealDef_44 n (v ∘ e)) (mvpolyPolyMvpolyDef_370 v e t n)]
    [Algebra.FormallyUnramified (matrixLinearDef_1596 (v ∘ e)) (schemesCurvesDef_704 v e t)] :
    Algebra.FormallyUnramified (mvpolyPolyIdealDef_44 n (v ∘ e)) (mvpolyPolyMvpolyDef_370 v e t n) := by
  let _ := schemesCurvesDef_808 v e n
  let _ := mvpolyPolyDef_916 v e t n
  let _ := schemesCurvesDef_288 v e t n
  have : IsScalarTower (mvpolyPolyIdealDef_44 n (v ∘ e)) (matrixLinearDef_1596 (v ∘ e)) (schemesCurvesDef_704 v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (mvpolyPolyIdealDef_44 n (v ∘ e)) (mvpolyPolyMvpolyDef_370 v e t n) (schemesCurvesDef_704 v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [schemes_curves_eq_lem_2528, schemes_curves_eq_lem_2324]
      apply Subtype.ext
      rw [schemes_curves_eq_lem_1830, schemes_curves_eq_lem_3216, schemes_curves_eq_lem_540, schemes_curves_eq_lem_978]
  have : IsLocalization (computable_eq_lem_464 (mvpolyPolyIdealDef_44 n (v ∘ e))) (matrixLinearDef_1596 (v ∘ e)) := by
    refine schemes_curves_prop_of_inj_lem_20 (fun x y h => ?_) (zmod_ne_zero_of_coeff_lem _ (schemes_curves_mem_lem_322 v e)) fun x => ?_
    · rw [schemes_curves_eq_lem_3756, schemes_curves_eq_lem_3756] at h
      have h' := congrArg Subtype.val h
      rw [schemes_curves_eq_lem_540, schemes_curves_eq_lem_540] at h'
      exact Subtype.ext h'
    obtain ⟨p, m, hm, h⟩ := mvpoly_poly_exists_lem_48 (v ∘ e) x.2
    refine ⟨(⟨aeval (v ∘ e) p, artin_galois_mem_of_mvpoly_poly_lem_90 (mvpolyPolyIdealDef_44 n (v ∘ e))
      (fun i => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) p⟩ : mvpolyPolyIdealDef_44 n (v ∘ e)),
      m, hm, ?_⟩
    rw [schemes_curves_eq_lem_3756]
    apply Subtype.ext
    rw [schemes_curves_eq_lem_540]
    push_cast
    exact h
  have : IsLocalization (Algebra.algebraMapSubmonoid (mvpolyPolyMvpolyDef_370 v e t n) (computable_eq_lem_464 (mvpolyPolyIdealDef_44 n (v ∘ e))))
      (schemesCurvesDef_704 v e t) := by
    change IsLocalization ((computable_eq_lem_464 (mvpolyPolyIdealDef_44 n (v ∘ e))).map (algebraMap (mvpolyPolyIdealDef_44 n (v ∘ e)) (mvpolyPolyMvpolyDef_370 v e t n)))
      (schemesCurvesDef_704 v e t)
    rw [schemes_curves_eq_lem_3240]
    refine schemes_curves_prop_of_inj_lem_20 (fun x y h => ?_) (zmod_ne_zero_of_coeff_lem _ (mvpoly_poly_mem_lem_180 v e t)) fun x => ?_
    · rw [schemes_curves_eq_lem_2324, schemes_curves_eq_lem_2324] at h
      have h' := congrArg Subtype.val h
      rw [schemes_curves_eq_lem_3216, schemes_curves_eq_lem_3216] at h'
      exact Subtype.ext h'
    obtain ⟨c, hc, m, hm, h⟩ := schemes_curves_ne_zero_lem_6 v e t n x.2
    refine ⟨⟨c, hc⟩, m, hm, ?_⟩
    rw [schemes_curves_eq_lem_2324]
    apply Subtype.ext
    rw [schemes_curves_eq_lem_3216]
    push_cast
    exact h
  have hloc : IsLocalizedModule (computable_eq_lem_464 (mvpolyPolyIdealDef_44 n (v ∘ e)))
      ((KaehlerDifferential.map (mvpolyPolyIdealDef_44 n (v ∘ e)) (matrixLinearDef_1596 (v ∘ e)) (mvpolyPolyMvpolyDef_370 v e t n)
        (schemesCurvesDef_704 v e t)).restrictScalars (mvpolyPolyIdealDef_44 n (v ∘ e))) := inferInstance
  suffices h : ∀ x : Ω[mvpolyPolyMvpolyDef_370 v e t n⁄mvpolyPolyIdealDef_44 n (v ∘ e)], x = 0 from
    ⟨⟨fun x y => (h x).trans (h y).symm⟩⟩
  intro x
  obtain ⟨c, hc⟩ := hloc.exists_of_eq (x₁ := x) (x₂ := 0)
    (@Subsingleton.elim _ Algebra.FormallyUnramified.subsingleton_kaehlerDifferential _ _)
  obtain ⟨_, m, hm, rfl⟩ := c
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
  have hz : m • x = 0 := by
    rw [smul_zero] at hc
    have hc' : (Int.castRingHom (mvpolyPolyIdealDef_44 n (v ∘ e)) m) • x = 0 := hc
    rwa [eq_intCast, Int.cast_smul_eq_zsmul] at hc'
  have hS : ((m : mvpolyPolyMvpolyDef_370 v e t n)) ∈ nonZeroDivisors (mvpolyPolyMvpolyDef_370 v e t n) := by
    refine mem_nonZeroDivisors_of_ne_zero fun h => hm0 ?_
    have := congrArg Subtype.val h
    push_cast at this
    exact_mod_cast this
  refine Module.Flat.isSMulRegular_of_nonZeroDivisors hS ?_
  change (m : mvpolyPolyMvpolyDef_370 v e t n) • x = (m : mvpolyPolyMvpolyDef_370 v e t n) • 0
  rw [smul_zero, Int.cast_smul_eq_zsmul]
  exact hz

end Rational


end Arithmetic2.AbelianHeights.PolynomialRingsNs1904.SchemesCurvesRationalNs
