import Proofs.MatrixLinear.PolynomialRingsNsHelpersMatrixLinearFinite

namespace PolynomialRingsNs
open IntermediateField WithZero
noncomputable section
variable {k Φ E L M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [MatrixLinearNs232 k Φ]
  [Field E] [Algebra k E] [MatrixLinearNs232 k E] [Field L] [Algebra k L] [MatrixLinearNs232 k L] [Field M] [Algebra k M] [MatrixLinearNs232 k M]

theorem convex_measure_eq_lem_52 (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := by
  obtain ⟨t, ht, -⟩ := MatrixLinearNs232.out (k := k) (Φ := E)
  have := matrix_linear_eq_lem_1434 (k := k) (t := φ t) fun h =>
    ht ((isAlgebraic_algHom_iff φ φ.injective).1 h)
  let _ := (inclusion (adjoin_simple_le_iff.2 ⟨t, rfl⟩ : k⟮φ t⟯ ≤ φ.fieldRange)).toAlgebra
  have : IsScalarTower k⟮φ t⟯ φ.fieldRange L := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k⟮φ t⟯ _ _

theorem abs_le_lem_580 (φ : E →ₐ[k] L) (w : Place k L) :
    ∃ p : Place k E × ℕ, 0 < p.2 ∧ ∀ u, w.nat_deg_exists_lem (φ u) = p.2 * p.1.nat_deg_exists_lem u := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_eq_lem_5426 (k := k) (w.val.valuationSubring.comap (φ : E →+* L))
    (fun c => w.artin_galois_iff_lem_30.1 (φ.commutes c ▸ w.artin_galois_eq_lem_1500 c : w.ArtinGaloisNs3068 (φ (algebraMap k E c)) 0)) fun h0 => by
      have := convex_measure_eq_lem_52 φ
      simpa using (w.artin_galois_iff_lem_16 (inv_ne_zero w.artin_galois_ne_zero_lem_320)).1 (w.artin_galois_iff_lem_30.2 (matrix_linear_mem_lem_26
        (R := φ.fieldRange) w.val.valuationSubring (fun ⟨_, r, hr⟩ => hr ▸ h0.ge (trivial : r ∈ ⊤))
          (IsIntegral.of_finite _ _)))
  have h1 : ∀ u, w.ArtinGaloisNs3068 (φ u) 0 ↔ v.ArtinGaloisNs3068 u 0 := fun u => w.artin_galois_iff_lem_30.trans (core_arithmetic_eq_lem_15176 u)
  have h2 := (h1 v.deriv_norm_eventually_lem⁻¹).not.2 (by simp [v.artin_galois_iff_lem_442, v.artin_galois_ne_zero_lem_320])
  rw [w.artin_galois_iff_lem_442, not_or, map_inv₀, w.artin_galois_eq_lem_9850] at h2
  refine ⟨(v, (w.nat_deg_exists_lem (φ v.deriv_norm_eventually_lem)).toNat), by omega, fun u => ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  exact v.matrix_linear_eq_lem_8534 (φ : E →+* L) w (fun u => (h1 u).2) u


def tensor_liouville_le_lem_2 (φ : E →ₐ[k] L) (w : Place k L) : Place k E := (abs_le_lem_580 φ w).choose.1
def IsArtinGaloisLtPred2 (φ : E →ₐ[k] L) (w : Place k L) : ℕ := (abs_le_lem_580 φ w).choose.2

theorem artin_galois_lt_lem_686 (φ : E →ₐ[k] L) (w : Place k L) : 0 < IsArtinGaloisLtPred2 φ w := (abs_le_lem_580 φ w).choose_spec.1
theorem artin_galois_iff_lem_626 (φ : E →ₐ[k] L) (w : Place k L) (u : E) : w.nat_deg_exists_lem (φ u) = IsArtinGaloisLtPred2 φ w * (tensor_liouville_le_lem_2 φ w).nat_deg_exists_lem u :=
  (abs_le_lem_580 φ w).choose_spec.2 u

theorem artin_galois_iff_lem_328 (φ : E →ₐ[k] L) (w : Place k L) (u : E) (n : ℤ) :
    w.ArtinGaloisNs3068 (φ u) (IsArtinGaloisLtPred2 φ w * n) ↔ (tensor_liouville_le_lem_2 φ w).ArtinGaloisNs3068 u n := by
  rw [Place.artin_galois_iff_lem_442, Place.artin_galois_iff_lem_442, artin_galois_iff_lem_626, map_eq_zero,
    mul_le_mul_iff_right₀ (by exact_mod_cast artin_galois_lt_lem_686 φ w)]

theorem artin_galois_iff_lem_674 (φ : E →ₐ[k] L) (w : Place k L) (u : E) : w.ArtinGaloisNs3068 (φ u) 1 ↔ (tensor_liouville_le_lem_2 φ w).ArtinGaloisNs3068 u 1 := by
  rw [Place.artin_galois_iff_lem_442, Place.artin_galois_iff_lem_442, artin_galois_iff_lem_626, map_eq_zero]
  exact or_congr_right (mul_pos_iff_of_pos_left (α := ℤ) (by exact_mod_cast artin_galois_lt_lem_686 φ w))

theorem artin_galois_iff_lem_436 (φ : E →ₐ[k] L) (w : Place k L) (u : E) : w.ArtinGaloisNs3068 (φ u) 0 ↔ (tensor_liouville_le_lem_2 φ w).ArtinGaloisNs3068 u 0 := by
  simpa using artin_galois_iff_lem_328 φ w u 0
theorem artin_galois_eq_lem_1292 (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) (w : Place k M) : tensor_liouville_le_lem_2 (ψ.comp φ) w = tensor_liouville_le_lem_2 φ (tensor_liouville_le_lem_2 ψ w) := Place.abs_le_lem_12 fun u hu =>
  (artin_galois_iff_lem_436 φ _ u).1 ((artin_galois_iff_lem_436 ψ w _).1 ((artin_galois_iff_lem_436 (ψ.comp φ) w u).2 hu))

theorem artin_galois_lt_lem_280 (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := convex_measure_eq_lem_52 φ

theorem artin_galois_lt_lem_434 (φ : E →ₐ[k] L) : 0 < artinGaloisDef_56 φ := by
  have := convex_measure_eq_lem_52 φ
  exact Module.finrank_pos


open IsDedekindDomain in
theorem sum_iff_of_prime_spectrum_lem (φ : E →ₐ[k] L) {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R E]
    [IsFractionRing R E] (h : ∀ c : k, algebraMap k E c ∈ (algebraMap R E).range)
    (p : HeightOneSpectrum R) : ∃ T : Finset (Place k L),
      (∀ w, w ∈ T ↔ tensor_liouville_le_lem_2 φ w = primeSpectrumDef h p) ∧ ∑ w ∈ T, IsArtinGaloisLtPred2 φ w = artinGaloisDef_56 φ := by
  classical
  let _ : Algebra E L := (φ : E →+* L).toAlgebra
  let _ : Algebra R L := ((φ : E →+* L).comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R E L := .of_algebraMap_eq fun _ => rfl
  have hr : Module.finrank E L = artinGaloisDef_56 φ := Algebra.finrank_eq_of_equiv_equiv
    (AlgEquiv.ofInjectiveField φ).toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  have : FiniteDimensional E L := Module.finite_of_finrank_pos (hr ▸ artin_galois_lt_lem_434 φ)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have := integralClosure.isDedekindDomain R E L
  have := integralClosure.isFractionRing_of_finite_extension (A := R) E L
  have := IsIntegralClosure.finite R E L (integralClosure R L)
  have : FaithfulSMul R (integralClosure R L) := (faithfulSMul_iff_algebraMap_injective _ _).2
    fun a b e => IsFractionRing.injective R E (φ.injective (congrArg Subtype.val e))
  have hc : ∀ c : k, ∃ r : R, algebraMap R L r = algebraMap k L c := fun c =>
    let ⟨r, hr⟩ := h c; ⟨r, (congrArg φ hr).trans (φ.commutes c)⟩
  have h' : ∀ c : k, algebraMap k L c ∈ (algebraMap (integralClosure R L) L).range := fun c =>
    let ⟨r, hr⟩ := hc c; ⟨algebraMap R _ r, hr⟩
  have hm : ∀ (P : HeightOneSpectrum (integralClosure R L)) s,
      (primeSpectrumDef h' P).ArtinGaloisNs3068 (algebraMap _ L s) 1 ↔ s ∈ P.asIdeal := fun P s =>
    (Place.artin_galois_iff_lem_208 _).trans (P.valuation_lt_one_iff_mem s)
  have := p.isMaximal
  have hP := fun P => IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (integralClosure R L) (P := P)
  let f : IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L) →
      HeightOneSpectrum (integralClosure R L) := fun P =>
    ⟨P, ((hP P).1 P.2).1, Ideal.ne_bot_of_mem_primesOver p.ne_bot ((hP P).1 P.2)⟩
  have key : ∀ P, tensor_liouville_le_lem_2 φ (primeSpectrumDef h' (f P)) = primeSpectrumDef h p ∧ IsArtinGaloisLtPred2 φ (primeSpectrumDef h' (f P)) =
      p.asIdeal.ramificationIdx' P.1 * p.asIdeal.inertiaDeg' P.1 := fun P => by
    have : (f P).asIdeal.LiesOver p.asIdeal := ((hP P).1 P.2).2
    have h1 : ∀ u, (primeSpectrumDef h' (f P)).nat_deg_exists_lem (φ u) =
        p.asIdeal.ramificationIdx' P.1 * (primeSpectrumDef h p).nat_deg_exists_lem u := fun u => by
      change -log ((f P).valuation L (algebraMap E L u)) = _ * -log (p.valuation E u)
      rw [← p.valuation_liesOver L (f P) u, log_pow, nsmul_eq_mul, mul_neg]
    have h2 : tensor_liouville_le_lem_2 φ (primeSpectrumDef h' (f P)) = primeSpectrumDef h p := (Place.abs_le_lem_12 fun u hu =>
      (artin_galois_iff_lem_436 φ _ u).1 ((Place.artin_galois_iff_lem_442 _).2 (((Place.artin_galois_iff_lem_442 _).1 hu).imp (by simp)
        fun h0 => by rw [h1]; positivity))).symm
    have h3 : p.asIdeal.inertiaDeg' (f P).asIdeal = 1 := by
      rw [Ideal.inertiaDeg'_algebraMap]
      refine ((LinearEquiv.ofBijective (Algebra.linearMap _ _) ⟨FaithfulSMul.algebraMap_injective _ _,
        fun x => ?_⟩).finrank_eq.symm).trans (Module.finrank_self _)
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hs⟩ := (primeSpectrumDef h' (f P)).abelian_heights_prop_of_mvpoly_poly_lem_34
        ((Place.artin_galois_iff_lem_30 _).2 ((f P).valuation_le_one s))
      obtain ⟨r, hr⟩ := hc c
      rw [← hr] at hs
      exact ⟨Ideal.Quotient.mk _ r, (Ideal.Quotient.eq.2 ((hm _ (s - algebraMap R _ r)).1 hs)).symm⟩
    have h4 := (artin_galois_iff_lem_626 φ _ _).symm.trans (h1 (primeSpectrumDef h p).deriv_norm_eventually_lem)
    rw [h2] at h4
    exact ⟨h2, by rw [h3]; simpa using h4⟩
  refine ⟨Finset.univ.image fun P => primeSpectrumDef h' (f P), fun w => ⟨fun hw => ?_, fun hw => ?_⟩, ?_⟩
  · obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    exact (key P).1
  · obtain ⟨P, rfl⟩ := w.matrix_linear_exists_lem_406 h' fun b => w.artin_galois_iff_lem_30.2 (matrix_linear_mem_lem_26 w.val.valuationSubring
      (fun r : R => w.artin_galois_iff_lem_30.1 ((artin_galois_iff_lem_436 φ w (algebraMap R E r)).2
        (hw ▸ (Place.artin_galois_iff_lem_30 _).2 (p.valuation_le_one r)))) b.2)
    refine Finset.mem_image.2 ⟨⟨P.asIdeal, (hP _).2 ⟨P.isPrime, ⟨Ideal.ext fun r => ?_⟩⟩⟩,
      Finset.mem_univ _, rfl⟩
    refine Iff.trans ?_ ((artin_galois_iff_lem_674 φ _ (algebraMap R E r)).symm.trans (hm P (algebraMap R _ r)))
    rw [hw, Place.artin_galois_iff_lem_208]
    exact (p.valuation_lt_one_iff_mem r).symm
  · rw [Finset.sum_image fun P _ Q _ e => Subtype.ext (Ideal.ext fun s =>
      (hm (f P) s).symm.trans ((show primeSpectrumDef h' (f P) = primeSpectrumDef h' (f Q) from e) ▸ hm (f Q) s)), ← hr,
      ← Ideal.sum_ramification_inertia (integralClosure R L) E L p.ne_bot, ← Finset.sum_coe_sort
        (IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L))]
    exact Finset.sum_congr rfl fun P _ => (key P).2

omit [CharZero k] [MatrixLinearNs232 k Φ] in
theorem Place.sum_iff_lem_90 (v : Place k Φ) {u : Φ} (h : v.nat_deg_exists_lem u ≠ 0) : Transcendental k u :=
  matrix_linear_ne_lem_2.2 fun c e => h (by simp [e])

theorem log_eventually_lem_32 (φ : E →ₐ[k] L) (v : Place k E) : ∃ T : Finset (Place k L),
    (∀ w, w ∈ T ↔ tensor_liouville_le_lem_2 φ w = v) ∧ ∑ w ∈ T, IsArtinGaloisLtPred2 φ w = artinGaloisDef_56 φ := by
  obtain ⟨_, _, -⟩ := matrix_linear_finite_lem (v.sum_iff_lem_90 (u := v.deriv_norm_eventually_lem) (by simp))
  obtain ⟨p, hp⟩ := v.matrix_linear_exists_lem_406 (artin_galois_mem_lem_718 v.deriv_norm_eventually_lem) fun b =>
    v.matrix_linear_prop_lem_794 (v.artin_galois_iff_lem_442.2 (by simp)) b.2
  simpa only [← hp] using sum_iff_of_prime_spectrum_lem φ (artin_galois_mem_lem_718 v.deriv_norm_eventually_lem) p

theorem abs_eq_lem_320 (φ : E →ₐ[k] L) (v : Place k E) : {w | tensor_liouville_le_lem_2 φ w = v}.Finite := let ⟨T, h, _⟩ := log_eventually_lem_32 φ v; T.finite_toSet.subset fun w hw => (h w).2 hw


def abs_le_lem_6 (φ : E →ₐ[k] L) (v : Place k E) : Finset (Place k L) := (abs_eq_lem_320 φ v).toFinset
@[simp] theorem sum_iff_lem_32 {φ : E →ₐ[k] L} {v : Place k E} {w : Place k L} : w ∈ abs_le_lem_6 φ v ↔ tensor_liouville_le_lem_2 φ w = v := by
  simp [abs_le_lem_6]

theorem sum_mem_lem_272 (φ : E →ₐ[k] L) (v : Place k E) : ∑ w ∈ abs_le_lem_6 φ v, IsArtinGaloisLtPred2 φ w = artinGaloisDef_56 φ := by
  obtain ⟨T, h, h'⟩ := log_eventually_lem_32 φ v
  rwa [show abs_le_lem_6 φ v = T from Finset.ext fun w => sum_iff_lem_32.trans (h w).symm]

theorem surj_eq_lem_28 (φ : E →ₐ[k] L) : Function.Surjective (tensor_liouville_le_lem_2 φ) := fun v =>
  let ⟨w, hw, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_mem_lem_272 φ v).trans_ne (artin_galois_lt_lem_434 φ).ne')
  ⟨w, sum_iff_lem_32.1 hw⟩


omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem finrank_sum_iff_lem {t : Φ} (ht : Transcendental k t) (h : k⟮t⟯ = ⊤) : MatrixLinearNs232 k Φ :=
  ⟨t, ht, h ▸ Module.finite_of_finrank_eq_succ IntermediateField.finrank_top⟩

open scoped algebraAdjoinAdjoin in
theorem sum_iff_lem_92 (u : Φ) : ∃ T : Finset (Place k Φ),
    (∀ v, v ∈ T ↔ 0 < v.nat_deg_exists_lem u) ∧ ∑ v ∈ T, v.nat_deg_exists_lem u = deg_ne_lem k u := by
  by_cases hu : IsAlgebraic k u
  · refine ⟨∅, fun v => iff_of_false (by simp) fun h => v.sum_iff_lem_90 h.ne' hu, ?_⟩
    rw [deg_ne_lem, Module.finrank_of_not_finite fun h => ?_]
    · rfl
    obtain ⟨t, ht, -⟩ := MatrixLinearNs232.out (k := k) (Φ := Φ)
    have := adjoin.finiteDimensional hu.isIntegral
    have := Module.Finite.trans (R := k) k⟮u⟯ Φ
    exact ht (IsAlgebraic.of_finite k t)
  have : MatrixLinearNs232 k k⟮u⟯ := finrank_sum_iff_lem (t := AdjoinSimple.gen k u) (fun h => hu h.algebraMap)
    (lift_injective k⟮u⟯ ((lift_adjoin_simple k k⟮u⟯ _).trans (lift_top k k⟮u⟯).symm))
  have := poly_ideal_mem_lem (k := k) u
  let x : Algebra.adjoin k {u} := ⟨u, Algebra.self_mem_adjoin_singleton k u⟩
  have hx : Prime x := by
    convert (MulEquiv.prime_iff (Polynomial.algEquivOfTranscendental k u hu)).2 Polynomial.prime_X
    exact (Polynomial.aeval_X x).symm
  let p : IsDedekindDomain.HeightOneSpectrum (Algebra.adjoin k {u}) :=
    ⟨Ideal.span {x}, (Ideal.span_singleton_prime hx.ne_zero).2 hx, by simpa using hx.ne_zero⟩
  have h : ∀ c : k, algebraMap k k⟮u⟯ c ∈ (algebraMap (Algebra.adjoin k {u}) k⟮u⟯).range :=
    fun c => ⟨algebraMap k _ c, rfl⟩
  obtain ⟨T, h1, h2⟩ := sum_iff_of_prime_spectrum_lem k⟮u⟯.val h p
  have h3 : ∀ v ∈ T, v.nat_deg_exists_lem u = IsArtinGaloisLtPred2 k⟮u⟯.val v := fun v core_arithmetic_eq_lem_15176 => by
    refine (artin_galois_iff_lem_626 k⟮u⟯.val v (algebraMap _ _ x)).trans ?_
    rw [(h1 v).1 core_arithmetic_eq_lem_15176, Place.nat_deg_exists_lem, show (primeSpectrumDef h p).val (algebraMap _ _ x) = _ from
      (p.valuation_of_algebraMap x).trans (p.intValuation_singleton hx.ne_zero rfl)]
    simp
  refine ⟨T, fun v => ⟨fun core_arithmetic_eq_lem_15176 => h3 v core_arithmetic_eq_lem_15176 ▸ Nat.cast_pos.2 (artin_galois_lt_lem_686 _ v), fun core_arithmetic_eq_lem_15176 => (h1 v).2 ?_⟩, by
    rw [Finset.sum_congr rfl h3, ← Nat.cast_sum, h2, artinGaloisDef_56, fieldRange_val, deg_ne_lem]⟩
  obtain ⟨P, hP⟩ := (tensor_liouville_le_lem_2 k⟮u⟯.val v).matrix_linear_exists_lem_406 h fun b => (artin_galois_iff_lem_436 _ v _).1
    (v.matrix_linear_prop_lem_794 (v.artin_galois_iff_lem_442.2 (Or.inr core_arithmetic_eq_lem_15176.le)) (isIntegral_algebraMap (x := b)))
  have h4 := (artin_galois_iff_lem_674 k⟮u⟯.val v (algebraMap _ _ x)).1 (v.artin_galois_iff_lem_442.2 (Or.inr core_arithmetic_eq_lem_15176))
  rw [hP, Place.artin_galois_iff_lem_208] at h4
  rw [hP, IsDedekindDomain.HeightOneSpectrum.ext (p.isMaximal.eq_of_le P.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 ((P.valuation_lt_one_iff_mem x).1 h4)))]

theorem abs_ne_zero_lem_46 (u : Φ) : {v : Place k Φ | v.nat_deg_exists_lem u ≠ 0}.Finite := by
  obtain ⟨T, h, -⟩ := sum_iff_lem_92 (k := k) u
  obtain ⟨T', h', -⟩ := sum_iff_lem_92 (k := k) u⁻¹
  refine (T.finite_toSet.union T'.finite_toSet).subset fun v core_arithmetic_eq_lem_15176 => ?_
  simpa [h, h'] using (lt_or_gt_of_ne core_arithmetic_eq_lem_15176).symm

theorem artin_galois_eq_of_sum_lem_4 (u : Φ) : ∑ᶠ v : Place k Φ, max (v.nat_deg_exists_lem u) 0 = deg_ne_lem k u := by
  obtain ⟨T, h, h'⟩ := sum_iff_lem_92 (k := k) u
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v core_arithmetic_eq_lem_15176 => (h v).2 (by simpa using core_arithmetic_eq_lem_15176), ← h']
  exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => max_eq_left ((h v).1 core_arithmetic_eq_lem_15176).le

theorem artin_galois_le_of_sum_lem_14 (u : Φ) : ∑ᶠ v : Place k Φ, max (-v.nat_deg_exists_lem u) 0 = deg_ne_lem k u := by
  have h : ∀ u : Φ, k⟮u⁻¹⟯ ≤ k⟮u⟯ := fun u =>
    adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k u))
  have h1 := artin_galois_eq_of_sum_lem_4 (k := k) u⁻¹
  rw [deg_ne_lem, le_antisymm (h u) (by simpa using h u⁻¹)] at h1
  simpa only [Place.artin_galois_eq_lem_9850, deg_ne_lem] using h1

theorem artin_galois_eq_lem_7552 (u : Φ) : Function.HasFiniteSupport fun v : Place k Φ => max (v.nat_deg_exists_lem u) 0 :=
  (abs_ne_zero_lem_46 u).subset fun v core_arithmetic_eq_lem_15176 h => core_arithmetic_eq_lem_15176 (by simp [h])
theorem sum_eq_zero_lem_30 (u : Φ) : Function.HasFiniteSupport fun v : Place k Φ => max (-v.nat_deg_exists_lem u) 0 :=
  (abs_ne_zero_lem_46 u).subset fun v core_arithmetic_eq_lem_15176 h => core_arithmetic_eq_lem_15176 (by simp [h])
theorem artin_galois_eq_zero_of_sum_lem_28 (u : Φ) : ∑ᶠ v : Place k Φ, v.nat_deg_exists_lem u = 0 := by
  rw [← sub_self (deg_ne_lem k u : ℤ)]
  nth_rw 1 [← artin_galois_eq_of_sum_lem_4]
  rw [← artin_galois_le_of_sum_lem_14, ← finsum_sub_distrib (artin_galois_eq_lem_7552 u) (sum_eq_zero_lem_30 u)]
  exact finsum_congr fun v => by omega


variable {ι : Type} [Fintype ι]
omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem Place.artin_galois_eq_lem_4280 (v : Place k Φ) (y : ι → Φ) (i : ι) : v.ArtinGaloisNs3068 (y i) (v.artinGaloisDef_1198 y) := by
  rw [Place.ArtinGaloisNs3068, Place.artinGaloisDef_1198, neg_neg]
  exact (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ i)).trans le_exp_log

omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem Place.artin_galois_exists_lem_832 (v : Place k Φ) {y : ι → Φ} (hy : y ≠ 0) : ∃ i, y i ≠ 0 ∧ v.nat_deg_exists_lem (y i) = v.artinGaloisDef_1198 y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ ⟨j, Finset.mem_univ j⟩ fun i => v.val (y i)
  refine ⟨i, fun h => hj ?_, by rw [Place.artinGaloisDef_1198, hi, Place.nat_deg_exists_lem]⟩
  simpa [h] using (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ j)).trans_eq hi

omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem Place.artin_galois_eq_lem_10102 (v : Place k Φ) {y : ι → Φ} (hy : y ≠ 0) {c : Φ} (hc : c ≠ 0) :
    v.artinGaloisDef_1198 (c • y) = v.nat_deg_exists_lem c + v.artinGaloisDef_1198 y := by
  obtain ⟨i, h1, h2⟩ := v.artin_galois_exists_lem_832 hy
  obtain ⟨j, h3, h4⟩ := v.artin_galois_exists_lem_832 (smul_ne_zero hc hy)
  have h5 := (v.artin_galois_iff_lem_16 (mul_ne_zero hc h1)).1 (v.artin_galois_eq_lem_4280 (c • y) i)
  have core_arithmetic_eq_lem_23628 := (v.artin_galois_iff_lem_16 h3).1 ((v.artin_galois_iff_lem_220 c).mul (v.artin_galois_eq_lem_4280 y j))
  rw [v.artin_galois_ne_zero_lem_4 hc h1] at h5
  omega

omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem abs_ne_zero_lem_164 (v : Place k Φ) : v.artinGaloisDef_1198 (0 : ι → Φ) = 0 := by
  rw [Place.artinGaloisDef_1198, (Finset.sup_eq_bot_iff (fun i => v.val ((0 : ι → Φ) i)) _).2
    fun i _ => map_zero v.val]
  rfl
theorem abs_ne_zero_lem_24 (y : ι → Φ) : {v : Place k Φ | v.artinGaloisDef_1198 y ≠ 0}.Finite := by
  by_cases hy : y = 0
  · simp [hy, abs_ne_zero_lem_164]
  exact (Set.finite_iUnion fun i => abs_ne_zero_lem_46 (y i)).subset fun v core_arithmetic_eq_lem_15176 =>
    let ⟨i, _, h⟩ := v.artin_galois_exists_lem_832 hy; Set.mem_iUnion.2 ⟨i, h.trans_ne core_arithmetic_eq_lem_15176⟩

theorem supp_sum_eq_lem (y : ι → Φ) (c : Φ) : Function.HasFiniteSupport fun v : Place k Φ => v.nat_deg_exists_lem c - v.artinGaloisDef_1198 y :=
  ((abs_ne_zero_lem_46 c).union (abs_ne_zero_lem_24 y)).subset (Function.support_sub _ _)
theorem artin_galois_ne_zero_of_sum_lem (y : ι → Φ) (c : Φ) : ht k y = ∑ᶠ v : Place k Φ, (v.nat_deg_exists_lem c - v.artinGaloisDef_1198 y) := by
  rw [finsum_sub_distrib (abs_ne_zero_lem_46 c) (abs_ne_zero_lem_24 y), artin_galois_eq_zero_of_sum_lem_28, ht, finsum_neg_distrib, zero_sub]
theorem artin_galois_eq_zero_lem_886 (y : ι → Φ) {c : Φ} (hc : c ≠ 0) : ht k (c • y) = ht k y := by
  by_cases hy : y = 0
  · simp [hy]
  rw [artin_galois_ne_zero_of_sum_lem _ c, ht]
  exact finsum_congr fun v => by rw [v.artin_galois_eq_lem_10102 hy hc]; ring

theorem log_height_le_lem_88 (y : ι → Φ) : 0 ≤ ht k y := by
  by_cases hy : y = 0
  · simp [hy, ht, abs_ne_zero_lem_164]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact artin_galois_ne_zero_of_sum_lem (k := k) y (y i) ▸ finsum_nonneg fun v => sub_nonneg.2 ((v.artin_galois_iff_lem_16 hi).1 (v.artin_galois_eq_lem_4280 y i))

theorem artin_galois_eq_lem_5984 (φ : E →ₐ[k] L) {f : Place k E → ℤ} (hf : Function.HasFiniteSupport f) :
    Function.HasFiniteSupport fun w => IsArtinGaloisLtPred2 φ w * f (tensor_liouville_le_lem_2 φ w) :=
  (Set.Finite.preimage' hf fun v _ => abs_eq_lem_320 φ v).subset fun _ hw => right_ne_zero_of_mul hw
theorem sum_eq_lem_2616 (φ : E →ₐ[k] L) {f : Place k E → ℤ} (hf : Function.HasFiniteSupport f) :
    ∑ᶠ w, IsArtinGaloisLtPred2 φ w * f (tensor_liouville_le_lem_2 φ w) = artinGaloisDef_56 φ * ∑ᶠ v, f v := by
  classical
  rw [finsum_eq_sum f hf, finsum_eq_sum_of_support_subset (s := hf.toFinset.biUnion (abs_le_lem_6 φ)) _
    fun w hw => Finset.mem_biUnion.2 ⟨_, hf.mem_toFinset.2 (right_ne_zero_of_mul hw), sum_iff_lem_32.2 rfl⟩,
    Finset.sum_biUnion fun v _ v' _ h =>
      Finset.disjoint_left.2 fun w h1 h2 => h ((sum_iff_lem_32.1 h1).symm.trans (sum_iff_lem_32.1 h2)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_mem_lem_272 φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [sum_iff_lem_32.1 hw]
theorem artin_galois_le_lem_164 {y : ι → Φ} {u : Φ} {j : ι}
    (h : u ≠ 0 → y j ≠ 0 ∧ ∀ v : Place k Φ, v.nat_deg_exists_lem u < 0 → v.artinGaloisDef_1198 y ≤ v.nat_deg_exists_lem (y j) + v.nat_deg_exists_lem u) :
    (deg_ne_lem k u : ℤ) ≤ ht k y := by
  rw [← artin_galois_le_of_sum_lem_14]
  by_cases hu : u = 0
  · simpa [hu] using log_height_le_lem_88 y
  rw [artin_galois_ne_zero_of_sum_lem _ (y j)]
  refine finsum_le_finsum (sum_eq_zero_lem_30 u) (supp_sum_eq_lem _ _) fun v => ?_
  have := (h hu).2 v
  have := (v.artin_galois_iff_lem_16 (h hu).1).1 (v.artin_galois_eq_lem_4280 y j)
  simp only
  omega
theorem linear_recurrence_eq_lem_410 (φ : E →ₐ[k] L) (y : ι → E) : ht k (fun i => φ (y i)) = artinGaloisDef_56 φ * ht k y := by
  by_cases hy : y = 0
  · rw [hy, show (fun i => φ ((0 : ι → E) i)) = 0 from funext fun _ => map_zero φ]
    simp [ht, abs_ne_zero_lem_164]
  rw [ht, ht, ← sum_eq_lem_2616 φ ((abs_ne_zero_lem_24 y).subset fun v core_arithmetic_eq_lem_15176 => neg_ne_zero.1 core_arithmetic_eq_lem_15176)]
  refine finsum_congr fun w => ?_
  obtain ⟨i, h1, h2⟩ := (tensor_liouville_le_lem_2 φ w).artin_galois_exists_lem_832 hy
  obtain ⟨j, h3, h4⟩ := w.artin_galois_exists_lem_832 (y := fun i => φ (y i)) fun h => h1 (by simpa using congrFun h i)
  have h5 := (w.artin_galois_iff_lem_16 ((map_ne_zero φ).2 h1)).1 (w.artin_galois_eq_lem_4280 (fun i => φ (y i)) i)
  have core_arithmetic_eq_lem_23628 := (w.artin_galois_iff_lem_16 h3).1 ((artin_galois_iff_lem_328 φ w _ _).2 ((tensor_liouville_le_lem_2 φ w).artin_galois_eq_lem_4280 y j))
  rw [artin_galois_iff_lem_626, h2] at h5
  linarith

theorem artin_galois_le_lem_2252 (y : ι → Φ) (i j : ι) : (deg_ne_lem k (y i / y j) : ℤ) ≤ ht k y := artin_galois_le_lem_164 fun h =>
  let ⟨hi, hj⟩ := div_ne_zero_iff.1 h
  ⟨hj, fun v _ => by simpa [v.sum_prod_ne_zero_lem_10 hi hj] using (v.artin_galois_iff_lem_16 hi).1 (v.artin_galois_eq_lem_4280 y i)⟩

theorem sum_le_lem_412 (y : ι → Φ) {j : ι} (hj : y j ≠ 0) : ht k y ≤ ∑ i, (deg_ne_lem k (y i / y j) : ℤ) := by
  simp only [← artin_galois_le_of_sum_lem_14]
  rw [artin_galois_ne_zero_of_sum_lem _ (y j), sum_finsum_comm _ _ fun i _ => sum_eq_zero_lem_30 (y i / y j)]
  refine finsum_le_finsum (supp_sum_eq_lem _ _) ((Set.finite_iUnion fun i => sum_eq_zero_lem_30 (y i / y j)).subset
    fun v core_arithmetic_eq_lem_15176 => let ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero core_arithmetic_eq_lem_15176; Set.mem_iUnion.2 ⟨i, h⟩)
    fun v => ?_
  obtain ⟨i, h1, h2⟩ := v.artin_galois_exists_lem_832 (y := y) fun h => hj (congrFun h j)
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => max (-v.nat_deg_exists_lem (y i / y j)) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_univ i))
  simp [v.sum_prod_ne_zero_lem_10 h1 hj, h2]

theorem artin_galois_le_of_sum_lem_2 {n : ℕ} (a : Fin (n + 1) → Φ) (ha : a ≠ 0) (u : Φ) (h : ∑ i, a i * u ^ (i : ℕ) = 0) :
    (deg_ne_lem k u : ℤ) ≤ ht k a := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (a · ≠ 0)) id
    (let ⟨i, hi⟩ := Function.ne_iff.1 ha; ⟨i, by simpa using hi⟩)
  have a0 := (Finset.mem_filter.1 hj).2
  refine artin_galois_le_lem_164 fun hu => ⟨a0, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  have h1 : v.ArtinGaloisNs3068 (a j * u ^ (j : ℕ)) (v.artinGaloisDef_1198 a + ((j : ℕ) - 1) * v.nat_deg_exists_lem u) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_eq_zero_iff_eq_neg] at h
    refine h ▸ (Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun i hi => ?_).mvpoly_poly_eq_lem_14
    by_cases h0 : a i = 0
    · simp [h0]
    have : (i : ℕ) < j := lt_of_le_of_ne (α := Fin (n + 1)) (hmax i (by simpa using h0))
      (Finset.ne_of_mem_erase hi)
    exact ((v.artin_galois_eq_lem_4280 a i).mul ((v.artin_galois_iff_lem_220 u).pow i)).mono
      (add_le_add le_rfl (mul_le_mul_of_nonpos_right (by omega) core_arithmetic_eq_lem_15176.le))
  rw [v.artin_galois_iff_lem_16 (mul_ne_zero a0 (pow_ne_zero _ hu)), v.artin_galois_ne_zero_lem_4 a0 (pow_ne_zero _ hu), v.artin_galois_eq_lem_18] at h1
  linarith

theorem sum_eq_lem_936 (y : ι → Φ) {b : ι} (hb : y b = 1) : ∃ c : ι → k,
    (∀ v : Place k Φ, v.artinGaloisDef_1198 y = min (v.nat_deg_exists_lem (∑ i, c i • y i)) 0) ∧ (deg_ne_lem k (∑ i, c i • y i) : ℤ) = ht k y := by
  classical
  have := (abs_ne_zero_lem_24 (k := k) y).to_subtype
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun v : {v : Place k Φ | v.artinGaloisDef_1198 y ≠ 0} => (⟨⟨⟨{u | v.1.ArtinGaloisNs3068 u (v.1.artinGaloisDef_1198 y + 1)}, Place.ArtinGaloisNs3068.add⟩,
      v.1.matrix_linear_eq_lem_12404 _⟩, fun c _ h => h.smul c⟩ : Submodule k Φ).comap (Fintype.linearCombination k y))
    fun v h => by
      obtain ⟨i, h1, h2⟩ := v.1.artin_galois_exists_lem_832 (y := y) fun h => by simpa [hb] using congrFun h b
      have h3 : v.1.ArtinGaloisNs3068 (Fintype.linearCombination k y (Pi.single i 1)) _ := h.ge trivial
      rw [Fintype.linearCombination_apply_single, one_smul, v.1.artin_galois_iff_lem_16 h1] at h3
      omega
  have key : ∀ v : Place k Φ, v.artinGaloisDef_1198 y = min (v.nat_deg_exists_lem (∑ i, c i • y i)) 0 := fun v => by
    have h1 := v.artin_galois_iff_lem_442.1 (Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 (s := Finset.univ) fun i _ => (v.artin_galois_eq_lem_4280 y i).smul (c i))
    have h2 : v.artinGaloisDef_1198 y ≤ 0 := by simpa [hb, v.artin_galois_iff_lem_442] using v.artin_galois_eq_lem_4280 y b
    by_cases h : v.artinGaloisDef_1198 y = 0
    · rcases h1 with h1 | h1
      · simp [h, h1]
      · omega
    · have h3 : ¬ v.ArtinGaloisNs3068 (∑ i, c i • y i) (v.artinGaloisDef_1198 y + 1) := hc ⟨v, h⟩
      rw [v.artin_galois_iff_lem_442, not_or] at h3
      have := h1.resolve_left h3.1
      omega
  exact ⟨c, key, (artin_galois_le_of_sum_lem_14 _).symm.trans (finsum_congr fun v => by rw [key]; omega)⟩


end
end PolynomialRingsNs
