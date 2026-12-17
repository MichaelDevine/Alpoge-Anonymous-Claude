module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683.KaehlerMvpolyNs
open MvPolynomial aux_sym_5167.AuxNs2876

def aux_decl_640 (A : Type*) [CommRing A] : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)

theorem eq_of_ring_hom_lem_359 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (aux_decl_640 A).map f = aux_decl_640 B := by
  ext x
  simp only [aux_decl_640, Submonoid.mem_map]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n, hn, by simp⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, ⟨n, hn, rfl⟩, by simp⟩

theorem localization_of_alg_hom_lem {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
    (hinj : Function.Injective (algebraMap A T)) (hunit : ∀ n : ℤ, n ≠ 0 → IsUnit (n : T))
    (hsurj : ∀ x : T, ∃ (p : A) (n : ℤ), n ≠ 0 ∧ x * n = algebraMap A T p) :
    IsLocalization (aux_decl_640 A) T := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, hn, rfl⟩
    simpa using hunit n (nonZeroDivisors.ne_zero hn)
  · intro x
    obtain ⟨p, n, hn, h⟩ := hsurj x
    exact ⟨(p, ⟨(n : A), n, mem_nonZeroDivisors_of_ne_zero hn, by simp⟩), by simpa using h⟩
  · intro x y h
    exact ⟨1, by simpa using hinj h⟩

theorem eq_of_mvpoly_ring_hom_lem_61 {ι T : Type*} [CommRing T] {f f' : MvPolynomial ι ℤ →+* T}
    (h : ∀ i, f (X i) = f' (X i)) : f = f' :=
  MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n) h

theorem aeval_of_mvpoly_lem_11 {ι T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (x : ι → T)
    (p : MvPolynomial ι ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section
variable {K σ ι : Type} [Field K]

theorem aux_sym_8037 {S : Type} [SetLike S K] [SubringClass S K] (T : S) {v : σ → K} (h : ∀ s, v s ∈ T)
    (p : MvPolynomial σ ℤ) : aeval v p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (h s)

theorem mvpoly_aeval_ne_zero_lem_7 [CharZero K] (w : ι → K) {q : K} (hq : q ∈ subalgebraDef_35 w) :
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

theorem aux_mem_lem_2349 (w : ι → K) (a : ℤ) : (a : K)⁻¹ ∈ subringDef_8 a.natAbs w := by
  have h1 : ((a.natAbs : ℕ) : K)⁻¹ ∈ subringDef_8 a.natAbs w := Subring.subset_closure (Set.mem_insert _ _)
  rcases Int.natAbs_eq a with h | h
  · have : (a : K) = ((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this]
    exact h1
  · have : (a : K) = -((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this, inv_neg]
    exact neg_mem h1

theorem mvpoly_aeval_eq_lem_92 (w : ι → K) (a : ℤ) {r : K} (hr : r ∈ subringDef_8 a.natAbs w) :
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

theorem aux_lem_6392 [CharZero K] (w : ι → K) (n : ℕ) : subringDef_8 n w ≤ (subalgebraDef_35 w).toSubring := by
  refine Subring.closure_le.2 ?_
  rintro x (rfl | ⟨i, rfl⟩)
  · have : ((n : K))⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [this]
    exact (subalgebraDef_35 w).algebraMap_mem _
  · exact Algebra.subset_adjoin ⟨i, rfl⟩

end

section AuxNs1802
variable {K σ ι : Type} [Field K] (v : σ → K) (e : ι → σ)

abbrev aux_sym_1281 (t : MvPolynomial σ ℤ) : Option σ → K := fun o => o.elim (aeval v t)⁻¹ v

abbrev mvpolySubalgebraDef_5 (t : MvPolynomial σ ℤ) (n : ℕ) : Subalgebra (subringDef_8 n (v ∘ e)) K :=
  Algebra.adjoin (subringDef_8 n (v ∘ e)) (Set.range (aux_sym_1281 v t))

variable (t : MvPolynomial σ ℤ)

theorem aux_mem_lem_643 (n : ℕ) (s : σ) : v s ∈ mvpolySubalgebraDef_5 v e t n :=
  Algebra.subset_adjoin ⟨some s, rfl⟩

theorem aeval_mem_of_mvpoly_lem_59 (n : ℕ) (p : MvPolynomial σ ℤ) : aeval v p ∈ mvpolySubalgebraDef_5 v e t n :=
  aux_sym_8037 _ (aux_mem_lem_643 v e t n) p

theorem aux_mem_lem_436 (n : ℕ) {r : K} (hr : r ∈ subringDef_8 n (v ∘ e)) : r ∈ mvpolySubalgebraDef_5 v e t n :=
  (mvpolySubalgebraDef_5 v e t n).algebraMap_mem (⟨r, hr⟩ : subringDef_8 n (v ∘ e))

theorem mvpoly_aeval_eq_lem_46 (a : ℤ) (hu : aeval v t ≠ 0) {b : K} (hb : b ∈ mvpolySubalgebraDef_5 v e t a.natAbs) :
    ∃ (p : MvPolynomial σ ℤ) (k : ℕ), b * ((a : K) * aeval v t) ^ k = aeval v p := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨o, rfl⟩ := hx
    cases o with
    | none =>
      refine ⟨C a, 1, ?_⟩
      simp only [aux_sym_1281, Option.elim_none, pow_one, eq_intCast, map_intCast]
      field_simp
    | some s => exact ⟨X s, 0, by simp⟩
  | algebraMap r =>
    obtain ⟨q, k, h⟩ := mvpoly_aeval_eq_lem_92 (v ∘ e) a r.2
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

def mvpolyIdealRingHomDef_13 : MvPolynomial σ ℤ ⧸ I →+* K :=
  Ideal.Quotient.lift I (aeval v).toRingHom fun p hp => (hI p).1 hp

theorem ideal_aeval_eq_of_mvpoly_lem_6 (p : MvPolynomial σ ℤ) : mvpolyIdealRingHomDef_13 v I hI (Ideal.Quotient.mk I p) = aeval v p := by
  simp [mvpolyIdealRingHomDef_13]

theorem aux_injective_lem_74 : Function.Injective (mvpolyIdealRingHomDef_13 v I hI) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [ideal_aeval_eq_of_mvpoly_lem_6] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((hI p).2 hx)

include hI in
theorem aux_lem_29120 [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    ∃ φ : Localization.Away (Ideal.Quotient.mk I (C a * t)) ≃+* mvpolySubalgebraDef_5 v e t a.natAbs,
      ∀ p, (φ (algebraMap _ _ (Ideal.Quotient.mk I p)) : K) = aeval v p := by
  have hmem : ∀ x, mvpolyIdealRingHomDef_13 v I hI x ∈ mvpolySubalgebraDef_5 v e t a.natAbs := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [ideal_aeval_eq_of_mvpoly_lem_6]
    exact aeval_mem_of_mvpoly_lem_59 v e t _ p
  let ψ : MvPolynomial σ ℤ ⧸ I →+* mvpolySubalgebraDef_5 v e t a.natAbs := (mvpolyIdealRingHomDef_13 v I hI).codRestrict _ hmem
  have hψ : ∀ p, (ψ (Ideal.Quotient.mk I p) : K) = aeval v p := fun p => ideal_aeval_eq_of_mvpoly_lem_6 v I hI p
  let _ : Algebra (MvPolynomial σ ℤ ⧸ I) (mvpolySubalgebraDef_5 v e t a.natAbs) := ψ.toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have hloc : IsLocalization (Submonoid.powers (Ideal.Quotient.mk I (C a * t))) (mvpolySubalgebraDef_5 v e t a.natAbs) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (ψ (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹ * (aeval v t)⁻¹, mul_mem
        (aux_mem_lem_436 v e t _ (aux_mem_lem_2349 _ a)) (Algebra.subset_adjoin ⟨none, rfl⟩)⟩,
        Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, hψ, map_mul, eq_intCast, map_intCast]
      push_cast
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := mvpoly_aeval_eq_lem_46 v e t a hu x.2
      refine ⟨(Ideal.Quotient.mk I p, ⟨Ideal.Quotient.mk I (C a * t) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (ψ (Ideal.Quotient.mk I (C a * t) ^ k) : K) = ψ (Ideal.Quotient.mk I p)
      rw [map_pow, Subalgebra.coe_pow, hψ, hψ, ← h]
      simp
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      exact aux_injective_lem_74 v I hI (congrArg Subtype.val h)
  refine ⟨(IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I (C a * t)))
    (Localization.Away (Ideal.Quotient.mk I (C a * t))) (mvpolySubalgebraDef_5 v e t a.natAbs)).toRingEquiv, fun p => ?_⟩
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
  exact hψ p

def mvpolyRingHomAevalDef_2 (n : ℕ) : MvPolynomial ι ℤ →+* mvpolySubalgebraDef_5 v e t n :=
  (aeval fun i => (⟨v (e i), aux_mem_lem_643 v e t n (e i)⟩ : mvpolySubalgebraDef_5 v e t n)).toRingHom

theorem aeval_eq_of_mvpoly_lem_105 (n : ℕ) (p : MvPolynomial ι ℤ) : (mvpolyRingHomAevalDef_2 v e t n p : K) = aeval (v ∘ e) p :=
  aeval_of_mvpoly_lem_11 (mvpolySubalgebraDef_5 v e t n).val.toRingHom _ p

include hI in
theorem alg_hom_iff_of_aeval_lem [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale ↔
      (mvpolyRingHomAevalDef_2 v e t a.natAbs).Etale := by
  obtain ⟨φ, hφ⟩ := aux_lem_29120 v e t I hI a ha hu
  set Φ := (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom with hΦ
  have h : φ.toRingHom.comp Φ = mvpolyRingHomAevalDef_2 v e t a.natAbs := by
    refine eq_of_mvpoly_ring_hom_lem_61 fun i => Subtype.ext ?_
    rw [aeval_eq_of_mvpoly_lem_105]
    simp [Φ, hφ]
  constructor
  · intro hE
    rw [← h]
    exact RingHom.Etale.respectsIso.1 Φ φ hE
  · intro hE
    have h' : Φ = φ.symm.toRingHom.comp (φ.toRingHom.comp Φ) := RingHom.ext fun x => by simp
    rw [h', h]
    exact RingHom.Etale.respectsIso.1 _ φ.symm hE

theorem mvpoly_alg_hom_injective_lem_3 (n : ℕ) (hE : (mvpolyRingHomAevalDef_2 v e t n).Etale) :
    Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K) := by
  let _ : Algebra (MvPolynomial ι ℤ) (mvpolySubalgebraDef_5 v e t n) := (mvpolyRingHomAevalDef_2 v e t n).toAlgebra
  have : Algebra.Etale (MvPolynomial ι ℤ) (mvpolySubalgebraDef_5 v e t n) := RingHom.etale_algebraMap.1 hE
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra aux_sym_8036
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := mvpolySubalgebraDef_5 v e t n)
    (mem_nonZeroDivisors_of_ne_zero aux_sym_8036)
  have h1 : p • (1 : mvpolySubalgebraDef_5 v e t n) = p • (0 : mvpolySubalgebraDef_5 v e t n) := by
    rw [smul_zero, Algebra.smul_def, mul_one]
    apply Subtype.ext
    change (mvpolyRingHomAevalDef_2 v e t n p : K) = 0
    rw [aeval_eq_of_mvpoly_lem_105]
    exact hp
  exact one_ne_zero (hreg h1)

def mvpolyRingHomSubringDef (n : ℕ) : MvPolynomial ι ℤ →+* subringDef_8 n (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩ :
    subringDef_8 n (v ∘ e))).toRingHom

theorem aeval_eq_of_mvpoly_lem_178 (n : ℕ) (p : MvPolynomial ι ℤ) : (mvpolyRingHomSubringDef v e n p : K) = aeval (v ∘ e) p :=
  aeval_of_mvpoly_lem_11 (subringDef_8 n (v ∘ e)).subtype _ p

theorem of_mvpoly_alg_hom_lem_12 [CharZero K] (a : ℤ) (ha : a ≠ 0)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    (mvpolyRingHomSubringDef v e a.natAbs).Etale := by
  let _ : Algebra (MvPolynomial ι ℤ) (subringDef_8 a.natAbs (v ∘ e)) := (mvpolyRingHomSubringDef v e a.natAbs).toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have : IsLocalization.Away (C a : MvPolynomial ι ℤ) (subringDef_8 a.natAbs (v ∘ e)) := by
    rw [IsLocalization.Away, isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (mvpolyRingHomSubringDef v e a.natAbs (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, aux_mem_lem_2349 _ a⟩, Subtype.ext ?_⟩)
      change (mvpolyRingHomSubringDef v e a.natAbs (C a) : K) * (a : K)⁻¹ = 1
      rw [aeval_eq_of_mvpoly_lem_178, aeval_C, algebraMap_int_eq, eq_intCast]
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := mvpoly_aeval_eq_lem_92 (v ∘ e) a x.2
      refine ⟨(p, ⟨C a ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (mvpolyRingHomSubringDef v e a.natAbs (C a ^ k) : K) = mvpolyRingHomSubringDef v e a.natAbs p
      rw [aeval_eq_of_mvpoly_lem_178, aeval_eq_of_mvpoly_lem_178, map_pow, aeval_C, algebraMap_int_eq, eq_intCast, h]
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      apply hinj
      have h' := congrArg Subtype.val h
      change (mvpolyRingHomSubringDef v e a.natAbs x : K) = mvpolyRingHomSubringDef v e a.natAbs y at h'
      rwa [aeval_eq_of_mvpoly_lem_178, aeval_eq_of_mvpoly_lem_178] at h'
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (C a))

end AuxNs1802

section Rational
variable {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ) (t : MvPolynomial σ ℤ)

abbrev subalgebraDef_26 : Subalgebra (subalgebraDef_35 (v ∘ e)) K := Algebra.adjoin (subalgebraDef_35 (v ∘ e)) (Set.range (aux_sym_1281 v t))

theorem aux_mem_lem_425 (n : ℕ) {x : K} (hx : x ∈ mvpolySubalgebraDef_5 v e t n) : x ∈ subalgebraDef_26 v e t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r => exact (subalgebraDef_26 v e t).algebraMap_mem (⟨r, aux_lem_6392 _ n r.2⟩ : subalgebraDef_35 (v ∘ e))
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem aux_ne_zero_lem_66 (n : ℕ) {b : K} (hb : b ∈ subalgebraDef_26 v e t) :
    ∃ c ∈ mvpolySubalgebraDef_5 v e t n, ∃ m : ℤ, m ≠ 0 ∧ b * m = c := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact ⟨x, Algebra.subset_adjoin hx, 1, one_ne_zero, by simp⟩
  | algebraMap q =>
    obtain ⟨p, m, hm, h⟩ := mvpoly_aeval_ne_zero_lem_7 (v ∘ e) q.2
    exact ⟨aeval (v ∘ e) p, aux_sym_8037 _ (fun i => aux_mem_lem_643 v e t n (e i)) p, m, hm, h⟩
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

theorem aux_lem_7400 {S : Type} [SetLike S K] [SubringClass S K] (T : S) (h : ∀ n : ℤ, (n : K)⁻¹ ∈ T)
    (n : ℤ) (hn : n ≠ 0) : IsUnit (n : T) :=
  isUnit_iff_exists_inv.2 ⟨⟨(n : K)⁻¹, h n⟩, Subtype.ext (by
    push_cast
    exact mul_inv_cancel₀ (Int.cast_ne_zero.2 hn))⟩

theorem aux_mem_lem_2026 (n : ℤ) : (n : K)⁻¹ ∈ subalgebraDef_35 (v ∘ e) := by
  have : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
  rw [this]
  exact (subalgebraDef_35 (v ∘ e)).algebraMap_mem _

theorem aux_mem_lem_1667 (n : ℤ) : (n : K)⁻¹ ∈ subalgebraDef_26 v e t :=
  (subalgebraDef_26 v e t).algebraMap_mem (⟨_, aux_mem_lem_2026 v e n⟩ : subalgebraDef_35 (v ∘ e))

def mvpolyRingHomAevalDef_11 : MvPolynomial ι ℤ →+* subalgebraDef_35 (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : subalgebraDef_35 (v ∘ e))).toRingHom

theorem aeval_eq_of_mvpoly_lem_161 (p : MvPolynomial ι ℤ) : (mvpolyRingHomAevalDef_11 v e p : K) = aeval (v ∘ e) p :=
  aeval_of_mvpoly_lem_11 (subalgebraDef_35 (v ∘ e)).val.toRingHom _ p

def ringHomDef_90 (n : ℕ) : mvpolySubalgebraDef_5 v e t n →+* subalgebraDef_26 v e t :=
  (mvpolySubalgebraDef_5 v e t n).val.toRingHom.codRestrict (subalgebraDef_26 v e t) fun x => aux_mem_lem_425 v e t n x.2

def ringHomDef_188 (n : ℕ) : subringDef_8 n (v ∘ e) →+* subalgebraDef_35 (v ∘ e) :=
  (subringDef_8 n (v ∘ e)).subtype.codRestrict (subalgebraDef_35 (v ∘ e)) fun x => aux_lem_6392 _ n x.2

theorem aux_eq_lem_13049 (n : ℕ) (x : mvpolySubalgebraDef_5 v e t n) : (ringHomDef_90 v e t n x : K) = x := by
  rw [ringHomDef_90, RingHom.codRestrict_apply]
  rfl

theorem aux_eq_lem_2449 (n : ℕ) (x : subringDef_8 n (v ∘ e)) : (ringHomDef_188 v e n x : K) = x := by
  rw [ringHomDef_188, RingHom.codRestrict_apply]
  rfl

theorem alg_hom_eq_lem_174 (q : subalgebraDef_35 (v ∘ e)) :
    ((algebraMap (subalgebraDef_35 (v ∘ e)) (subalgebraDef_26 v e t) q : subalgebraDef_26 v e t) : K) = q := by
  rw [Subalgebra.coe_algebraMap]
  rfl

omit [CharZero K] in
theorem alg_hom_eq_lem_99 (n : ℕ) (r : subringDef_8 n (v ∘ e)) :
    ((algebraMap (subringDef_8 n (v ∘ e)) (mvpolySubalgebraDef_5 v e t n) r : mvpolySubalgebraDef_5 v e t n) : K) = r := by
  rw [Subalgebra.coe_algebraMap]
  rfl

@[instance_reducible] def aux_sym_3972 (n : ℕ) : Algebra (MvPolynomial ι ℤ) (mvpolySubalgebraDef_5 v e t n) :=
  (mvpolyRingHomAevalDef_2 v e t n).toAlgebra
@[instance_reducible] def mvpolyDef_80 : Algebra (MvPolynomial ι ℤ) (subalgebraDef_35 (v ∘ e)) := (mvpolyRingHomAevalDef_11 v e).toAlgebra
@[instance_reducible] def auxDef_8759 (n : ℕ) : Algebra (mvpolySubalgebraDef_5 v e t n) (subalgebraDef_26 v e t) :=
  (ringHomDef_90 v e t n).toAlgebra
@[instance_reducible] def mvpolyAlgHomDef_3 : Algebra (MvPolynomial ι ℤ) (subalgebraDef_26 v e t) :=
  ((algebraMap (subalgebraDef_35 (v ∘ e)) (subalgebraDef_26 v e t)).comp (mvpolyRingHomAevalDef_11 v e)).toAlgebra

@[instance_reducible] def auxDef_13081 (n : ℕ) : Algebra (subringDef_8 n (v ∘ e)) (subalgebraDef_35 (v ∘ e)) :=
  (ringHomDef_188 v e n).toAlgebra
@[instance_reducible] def algHomDef_84 (n : ℕ) : Algebra (subringDef_8 n (v ∘ e)) (subalgebraDef_26 v e t) :=
  ((algebraMap (subalgebraDef_35 (v ∘ e)) (subalgebraDef_26 v e t)).comp (ringHomDef_188 v e n)).toAlgebra

theorem alg_hom_eq_lem_384 (n : ℕ) (x : subringDef_8 n (v ∘ e)) :
    @algebraMap _ _ _ _ (auxDef_13081 v e n) x = ringHomDef_188 v e n x := rfl
theorem alg_hom_lem_130 (n : ℕ) (x : subringDef_8 n (v ∘ e)) :
    @algebraMap _ _ _ _ (algHomDef_84 v e t n) x =
      algebraMap (subalgebraDef_35 (v ∘ e)) (subalgebraDef_26 v e t) (ringHomDef_188 v e n x) :=
  rfl
omit [CharZero K] in
theorem alg_hom_eq_of_mvpoly_lem_13 (n : ℕ) (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (aux_sym_3972 v e t n) p = mvpolyRingHomAevalDef_2 v e t n p := rfl
theorem alg_hom_eq_of_mvpoly_lem_7 (p : MvPolynomial ι ℤ) : @algebraMap _ _ _ _ (mvpolyDef_80 v e) p = mvpolyRingHomAevalDef_11 v e p := rfl
theorem alg_hom_eq_lem_227 (n : ℕ) (x : mvpolySubalgebraDef_5 v e t n) :
    @algebraMap _ _ _ _ (auxDef_8759 v e t n) x = ringHomDef_90 v e t n x := rfl
theorem alg_hom_eq_of_mvpoly_lem_9 (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (mvpolyAlgHomDef_3 v e t) p = algebraMap (subalgebraDef_35 (v ∘ e)) (subalgebraDef_26 v e t) (mvpolyRingHomAevalDef_11 v e p) := rfl

theorem of_mvpoly_alg_hom_lem_26 (n : ℕ) (hE : (mvpolyRingHomAevalDef_2 v e t n).Etale)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    Algebra.FormallyEtale (subalgebraDef_35 (v ∘ e)) (subalgebraDef_26 v e t) := by
  let _ := aux_sym_3972 v e t n
  let _ := mvpolyDef_80 v e
  let _ := auxDef_8759 v e t n
  let _ := mvpolyAlgHomDef_3 v e t
  have : IsScalarTower (MvPolynomial ι ℤ) (subalgebraDef_35 (v ∘ e)) (subalgebraDef_26 v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (MvPolynomial ι ℤ) (mvpolySubalgebraDef_5 v e t n) (subalgebraDef_26 v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [alg_hom_eq_of_mvpoly_lem_9, alg_hom_eq_of_mvpoly_lem_13, alg_hom_eq_lem_227]
      apply Subtype.ext
      rw [alg_hom_eq_lem_174, aux_eq_lem_13049, aeval_eq_of_mvpoly_lem_105, aeval_eq_of_mvpoly_lem_161]
  have : Algebra.Etale (MvPolynomial ι ℤ) (mvpolySubalgebraDef_5 v e t n) := RingHom.etale_algebraMap.1 hE
  have : IsLocalization (aux_decl_640 (MvPolynomial ι ℤ)) (subalgebraDef_35 (v ∘ e)) := by
    refine localization_of_alg_hom_lem (fun p q h => hinj ?_) (aux_lem_7400 _ (aux_mem_lem_2026 v e)) fun x => ?_
    · rw [alg_hom_eq_of_mvpoly_lem_7, alg_hom_eq_of_mvpoly_lem_7] at h
      have h' := congrArg Subtype.val h
      rwa [aeval_eq_of_mvpoly_lem_161, aeval_eq_of_mvpoly_lem_161] at h'
    · obtain ⟨p, m, hm, h⟩ := mvpoly_aeval_ne_zero_lem_7 (v ∘ e) x.2
      refine ⟨p, m, hm, ?_⟩
      rw [alg_hom_eq_of_mvpoly_lem_7]
      apply Subtype.ext
      rw [aeval_eq_of_mvpoly_lem_161, ← h]
      push_cast
      rfl
  have : IsLocalization ((aux_decl_640 (MvPolynomial ι ℤ)).map (algebraMap (MvPolynomial ι ℤ) (mvpolySubalgebraDef_5 v e t n)))
      (subalgebraDef_26 v e t) := by
    rw [eq_of_ring_hom_lem_359]
    refine localization_of_alg_hom_lem (fun x y h => ?_) (aux_lem_7400 _ (aux_mem_lem_1667 v e t)) fun x => ?_
    · rw [alg_hom_eq_lem_227, alg_hom_eq_lem_227] at h
      have h' := congrArg Subtype.val h
      rw [aux_eq_lem_13049, aux_eq_lem_13049] at h'
      exact Subtype.ext h'
    · obtain ⟨c, hc, m, hm, h⟩ := aux_ne_zero_lem_66 v e t n x.2
      refine ⟨⟨c, hc⟩, m, hm, ?_⟩
      rw [alg_hom_eq_lem_227]
      apply Subtype.ext
      rw [aux_eq_lem_13049]
      push_cast
      exact h
  exact Algebra.FormallyEtale.localization_map (S := mvpolySubalgebraDef_5 v e t n) (aux_decl_640 (MvPolynomial ι ℤ))

theorem aux_lem_5227 (n : ℕ)
    [Algebra.FormallySmooth (subringDef_8 n (v ∘ e)) (mvpolySubalgebraDef_5 v e t n)]
    [Algebra.FormallyUnramified (subalgebraDef_35 (v ∘ e)) (subalgebraDef_26 v e t)] :
    Algebra.FormallyUnramified (subringDef_8 n (v ∘ e)) (mvpolySubalgebraDef_5 v e t n) := by
  let _ := auxDef_13081 v e n
  let _ := auxDef_8759 v e t n
  let _ := algHomDef_84 v e t n
  have : IsScalarTower (subringDef_8 n (v ∘ e)) (subalgebraDef_35 (v ∘ e)) (subalgebraDef_26 v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (subringDef_8 n (v ∘ e)) (mvpolySubalgebraDef_5 v e t n) (subalgebraDef_26 v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [alg_hom_lem_130, alg_hom_eq_lem_227]
      apply Subtype.ext
      rw [alg_hom_eq_lem_174, aux_eq_lem_13049, aux_eq_lem_2449, alg_hom_eq_lem_99]
  have : IsLocalization (aux_decl_640 (subringDef_8 n (v ∘ e))) (subalgebraDef_35 (v ∘ e)) := by
    refine localization_of_alg_hom_lem (fun x y h => ?_) (aux_lem_7400 _ (aux_mem_lem_2026 v e)) fun x => ?_
    · rw [alg_hom_eq_lem_384, alg_hom_eq_lem_384] at h
      have h' := congrArg Subtype.val h
      rw [aux_eq_lem_2449, aux_eq_lem_2449] at h'
      exact Subtype.ext h'
    obtain ⟨p, m, hm, h⟩ := mvpoly_aeval_ne_zero_lem_7 (v ∘ e) x.2
    refine ⟨(⟨aeval (v ∘ e) p, aux_sym_8037 (subringDef_8 n (v ∘ e))
      (fun i => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) p⟩ : subringDef_8 n (v ∘ e)),
      m, hm, ?_⟩
    rw [alg_hom_eq_lem_384]
    apply Subtype.ext
    rw [aux_eq_lem_2449]
    push_cast
    exact h
  have : IsLocalization (Algebra.algebraMapSubmonoid (mvpolySubalgebraDef_5 v e t n) (aux_decl_640 (subringDef_8 n (v ∘ e))))
      (subalgebraDef_26 v e t) := by
    change IsLocalization ((aux_decl_640 (subringDef_8 n (v ∘ e))).map (algebraMap (subringDef_8 n (v ∘ e)) (mvpolySubalgebraDef_5 v e t n)))
      (subalgebraDef_26 v e t)
    rw [eq_of_ring_hom_lem_359]
    refine localization_of_alg_hom_lem (fun x y h => ?_) (aux_lem_7400 _ (aux_mem_lem_1667 v e t)) fun x => ?_
    · rw [alg_hom_eq_lem_227, alg_hom_eq_lem_227] at h
      have h' := congrArg Subtype.val h
      rw [aux_eq_lem_13049, aux_eq_lem_13049] at h'
      exact Subtype.ext h'
    obtain ⟨c, hc, m, hm, h⟩ := aux_ne_zero_lem_66 v e t n x.2
    refine ⟨⟨c, hc⟩, m, hm, ?_⟩
    rw [alg_hom_eq_lem_227]
    apply Subtype.ext
    rw [aux_eq_lem_13049]
    push_cast
    exact h
  have hloc : IsLocalizedModule (aux_decl_640 (subringDef_8 n (v ∘ e)))
      ((KaehlerDifferential.map (subringDef_8 n (v ∘ e)) (subalgebraDef_35 (v ∘ e)) (mvpolySubalgebraDef_5 v e t n)
        (subalgebraDef_26 v e t)).restrictScalars (subringDef_8 n (v ∘ e))) := inferInstance
  suffices h : ∀ x : Ω[mvpolySubalgebraDef_5 v e t n⁄subringDef_8 n (v ∘ e)], x = 0 from
    ⟨⟨fun x y => (h x).trans (h y).symm⟩⟩
  intro x
  obtain ⟨c, hc⟩ := hloc.exists_of_eq (x₁ := x) (x₂ := 0)
    (@Subsingleton.elim _ Algebra.FormallyUnramified.subsingleton_kaehlerDifferential _ _)
  obtain ⟨_, m, hm, rfl⟩ := c
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
  have hz : m • x = 0 := by
    rw [smul_zero] at hc
    have hc' : (Int.castRingHom (subringDef_8 n (v ∘ e)) m) • x = 0 := hc
    rwa [eq_intCast, Int.cast_smul_eq_zsmul] at hc'
  have hS : ((m : mvpolySubalgebraDef_5 v e t n)) ∈ nonZeroDivisors (mvpolySubalgebraDef_5 v e t n) := by
    refine mem_nonZeroDivisors_of_ne_zero fun h => hm0 ?_
    have := congrArg Subtype.val h
    push_cast at this
    exact_mod_cast this
  refine Module.Flat.isSMulRegular_of_nonZeroDivisors hS ?_
  change (m : mvpolySubalgebraDef_5 v e t n) • x = (m : mvpolySubalgebraDef_5 v e t n) • 0
  rw [smul_zero, Int.cast_smul_eq_zsmul]
  exact hz

end Rational


end aux_sym_5167.aux_sym_6953.AuxNs5683.KaehlerMvpolyNs
