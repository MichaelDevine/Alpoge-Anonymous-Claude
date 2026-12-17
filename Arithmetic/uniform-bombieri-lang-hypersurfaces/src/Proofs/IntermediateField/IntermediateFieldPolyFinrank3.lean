import Proofs.IntermediateField.IntermediateFieldValuationMvpoly24

namespace AuxNs
open IntermediateField WithZero
noncomputable section
variable {k Φ E L M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [AuxNs699 k Φ]
  [Field E] [Algebra k E] [AuxNs699 k E] [Field L] [Algebra k L] [AuxNs699 k L] [Field M] [Algebra k M] [AuxNs699 k M]

theorem aux_lem_204 (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := by
  obtain ⟨t, ht, -⟩ := AuxNs699.out (k := k) (Φ := E)
  have := aux_lem_3407 (k := k) (t := φ t) fun h =>
    ht ((isAlgebraic_algHom_iff φ φ.injective).1 h)
  let _ := (inclusion (adjoin_simple_le_iff.2 ⟨t, rfl⟩ : k⟮φ t⟯ ≤ φ.fieldRange)).toAlgebra
  have : IsScalarTower k⟮φ t⟯ φ.fieldRange L := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k⟮φ t⟯ _ _

theorem aux_lem_8555 (φ : E →ₐ[k] L) (w : aux_sym_9762 k L) :
    ∃ p : aux_sym_9762 k E × ℕ, 0 < p.2 ∧ ∀ u, w.aux_sym_61 (φ u) = p.2 * p.1.aux_sym_61 u := by
  obtain ⟨v, aux_sym_6589⟩ := aux_lem_24376 (k := k) (w.val.valuationSubring.comap (φ : E →+* L))
    (fun c => w.aux_iff_lem_68.1 (φ.commutes c ▸ w.aux_sym_1816 c : w.aux_sym_10637 (φ (algebraMap k E c)) 0)) fun h0 => by
      have := aux_lem_204 φ
      simpa using (w.aux_iff_lem_29 (inv_ne_zero w.aux_ne_zero_lem_451)).1 (w.aux_iff_lem_68.2 (aux_sym_321
        (R := φ.fieldRange) w.val.valuationSubring (fun ⟨_, r, hr⟩ => hr ▸ h0.ge (trivial : r ∈ ⊤))
          (IsIntegral.of_finite _ _)))
  have h1 : ∀ u, w.aux_sym_10637 (φ u) 0 ↔ v.aux_sym_10637 u 0 := fun u => w.aux_iff_lem_68.trans (aux_sym_6589 u)
  have h2 := (h1 v.aux_sym_4795⁻¹).not.2 (by simp [v.aux_sym_6017, v.aux_ne_zero_lem_451])
  rw [w.aux_sym_6017, not_or, map_inv₀, w.aux_eq_lem_15486] at h2
  refine ⟨(v, (w.aux_sym_61 (φ v.aux_sym_4795)).toNat), by omega, fun u => ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  exact v.eq_of_ring_hom_lem_273 (φ : E →+* L) w (fun u => (h1 u).2) u


def aux_sym_81 (φ : E →ₐ[k] L) (w : aux_sym_9762 k L) : aux_sym_9762 k E := (aux_lem_8555 φ w).choose.1
def aux_sym_204 (φ : E →ₐ[k] L) (w : aux_sym_9762 k L) : ℕ := (aux_lem_8555 φ w).choose.2

theorem lt_of_alg_hom_lem_26 (φ : E →ₐ[k] L) (w : aux_sym_9762 k L) : 0 < aux_sym_204 φ w := (aux_lem_8555 φ w).choose_spec.1
theorem aux_eq_lem_12350 (φ : E →ₐ[k] L) (w : aux_sym_9762 k L) (u : E) : w.aux_sym_61 (φ u) = aux_sym_204 φ w * (aux_sym_81 φ w).aux_sym_61 u :=
  (aux_lem_8555 φ w).choose_spec.2 u

theorem iff_of_alg_hom_lem_15 (φ : E →ₐ[k] L) (w : aux_sym_9762 k L) (u : E) (n : ℤ) :
    w.aux_sym_10637 (φ u) (aux_sym_204 φ w * n) ↔ (aux_sym_81 φ w).aux_sym_10637 u n := by
  rw [aux_sym_9762.aux_sym_6017, aux_sym_9762.aux_sym_6017, aux_eq_lem_12350, map_eq_zero,
    mul_le_mul_iff_right₀ (by exact_mod_cast lt_of_alg_hom_lem_26 φ w)]

theorem iff_of_alg_hom_lem_34 (φ : E →ₐ[k] L) (w : aux_sym_9762 k L) (u : E) : w.aux_sym_10637 (φ u) 1 ↔ (aux_sym_81 φ w).aux_sym_10637 u 1 := by
  rw [aux_sym_9762.aux_sym_6017, aux_sym_9762.aux_sym_6017, aux_eq_lem_12350, map_eq_zero]
  exact or_congr_right (mul_pos_iff_of_pos_left (α := ℤ) (by exact_mod_cast lt_of_alg_hom_lem_26 φ w))

theorem iff_of_alg_hom_lem_22 (φ : E →ₐ[k] L) (w : aux_sym_9762 k L) (u : E) : w.aux_sym_10637 (φ u) 0 ↔ (aux_sym_81 φ w).aux_sym_10637 u 0 := by
  simpa using iff_of_alg_hom_lem_15 φ w u 0
theorem aux_eq_lem_2257 (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) (w : aux_sym_9762 k M) : aux_sym_81 (ψ.comp φ) w = aux_sym_81 φ (aux_sym_81 ψ w) := aux_sym_9762.aux_eq_lem_154 fun u hu =>
  (iff_of_alg_hom_lem_22 φ _ u).1 ((iff_of_alg_hom_lem_22 ψ w _).1 ((iff_of_alg_hom_lem_22 (ψ.comp φ) w u).2 hu))

theorem of_alg_hom_lem_76 (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := aux_lem_204 φ

theorem lt_of_alg_hom_lem_17 (φ : E →ₐ[k] L) : 0 < aux_sym_332 φ := by
  have := aux_lem_204 φ
  exact Module.finrank_pos


open IsDedekindDomain in
theorem finset_sum_iff_of_alg_hom_lem (φ : E →ₐ[k] L) {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R E]
    [IsFractionRing R E] (h : ∀ c : k, algebraMap k E c ∈ (algebraMap R E).range)
    (p : HeightOneSpectrum R) : ∃ T : Finset (aux_sym_9762 k L),
      (∀ w, w ∈ T ↔ aux_sym_81 φ w = valuationAlgHomDef h p) ∧ ∑ w ∈ T, aux_sym_204 φ w = aux_sym_332 φ := by
  classical
  let _ : Algebra E L := (φ : E →+* L).toAlgebra
  let _ : Algebra R L := ((φ : E →+* L).comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R E L := .of_algebraMap_eq fun _ => rfl
  have hr : Module.finrank E L = aux_sym_332 φ := Algebra.finrank_eq_of_equiv_equiv
    (AlgEquiv.ofInjectiveField φ).toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  have : FiniteDimensional E L := Module.finite_of_finrank_pos (hr ▸ lt_of_alg_hom_lem_17 φ)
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
      (valuationAlgHomDef h' P).aux_sym_10637 (algebraMap _ L s) 1 ↔ s ∈ P.asIdeal := fun P s =>
    (aux_sym_9762.aux_iff_lem_631 _).trans (P.valuation_lt_one_iff_mem s)
  have := p.isMaximal
  have hP := fun P => IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (integralClosure R L) (P := P)
  let f : IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L) →
      HeightOneSpectrum (integralClosure R L) := fun P =>
    ⟨P, ((hP P).1 P.2).1, Ideal.ne_bot_of_mem_primesOver p.ne_bot ((hP P).1 P.2)⟩
  have key : ∀ P, aux_sym_81 φ (valuationAlgHomDef h' (f P)) = valuationAlgHomDef h p ∧ aux_sym_204 φ (valuationAlgHomDef h' (f P)) =
      p.asIdeal.ramificationIdx' P.1 * p.asIdeal.inertiaDeg' P.1 := fun P => by
    have : (f P).asIdeal.LiesOver p.asIdeal := ((hP P).1 P.2).2
    have h1 : ∀ u, (valuationAlgHomDef h' (f P)).aux_sym_61 (φ u) =
        p.asIdeal.ramificationIdx' P.1 * (valuationAlgHomDef h p).aux_sym_61 u := fun u => by
      change -log ((f P).valuation L (algebraMap E L u)) = _ * -log (p.valuation E u)
      rw [← p.valuation_liesOver L (f P) u, log_pow, nsmul_eq_mul, mul_neg]
    have h2 : aux_sym_81 φ (valuationAlgHomDef h' (f P)) = valuationAlgHomDef h p := (aux_sym_9762.aux_eq_lem_154 fun u hu =>
      (iff_of_alg_hom_lem_22 φ _ u).1 ((aux_sym_9762.aux_sym_6017 _).2 (((aux_sym_9762.aux_sym_6017 _).1 hu).imp (by simp)
        fun h0 => by rw [h1]; positivity))).symm
    have h3 : p.asIdeal.inertiaDeg' (f P).asIdeal = 1 := by
      rw [Ideal.inertiaDeg'_algebraMap]
      refine ((LinearEquiv.ofBijective (Algebra.linearMap _ _) ⟨FaithfulSMul.algebraMap_injective _ _,
        fun x => ?_⟩).finrank_eq.symm).trans (Module.finrank_self _)
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hs⟩ := (valuationAlgHomDef h' (f P)).aux_lem_9818
        ((aux_sym_9762.aux_iff_lem_68 _).2 ((f P).valuation_le_one s))
      obtain ⟨r, hr⟩ := hc c
      rw [← hr] at hs
      exact ⟨Ideal.Quotient.mk _ r, (Ideal.Quotient.eq.2 ((hm _ (s - algebraMap R _ r)).1 hs)).symm⟩
    have h4 := (aux_eq_lem_12350 φ _ _).symm.trans (h1 (valuationAlgHomDef h p).aux_sym_4795)
    rw [h2] at h4
    exact ⟨h2, by rw [h3]; simpa using h4⟩
  refine ⟨Finset.univ.image fun P => valuationAlgHomDef h' (f P), fun w => ⟨fun hw => ?_, fun hw => ?_⟩, ?_⟩
  · obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    exact (key P).1
  · obtain ⟨P, rfl⟩ := w.eq_of_alg_hom_lem_77 h' fun b => w.aux_iff_lem_68.2 (aux_sym_321 w.val.valuationSubring
      (fun r : R => w.aux_iff_lem_68.1 ((iff_of_alg_hom_lem_22 φ w (algebraMap R E r)).2
        (hw ▸ (aux_sym_9762.aux_iff_lem_68 _).2 (p.valuation_le_one r)))) b.2)
    refine Finset.mem_image.2 ⟨⟨P.asIdeal, (hP _).2 ⟨P.isPrime, ⟨Ideal.ext fun r => ?_⟩⟩⟩,
      Finset.mem_univ _, rfl⟩
    refine Iff.trans ?_ ((iff_of_alg_hom_lem_34 φ _ (algebraMap R E r)).symm.trans (hm P (algebraMap R _ r)))
    rw [hw, aux_sym_9762.aux_iff_lem_631]
    exact (p.valuation_lt_one_iff_mem r).symm
  · rw [Finset.sum_image fun P _ Q _ e => Subtype.ext (Ideal.ext fun s =>
      (hm (f P) s).symm.trans ((show valuationAlgHomDef h' (f P) = valuationAlgHomDef h' (f Q) from e) ▸ hm (f Q) s)), ← hr,
      ← Ideal.sum_ramification_inertia (integralClosure R L) E L p.ne_bot, ← Finset.sum_coe_sort
        (IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L))]
    exact Finset.sum_congr rfl fun P _ => (key P).2

omit [CharZero k] [AuxNs699 k Φ] in
theorem aux_sym_9762.aux_lem_29045 (v : aux_sym_9762 k Φ) {u : Φ} (h : v.aux_sym_61 u ≠ 0) : Transcendental k u :=
  aux_iff_lem_63.2 fun c e => h (by simp [e])

theorem aux_lem_28257 (φ : E →ₐ[k] L) (v : aux_sym_9762 k E) : ∃ T : Finset (aux_sym_9762 k L),
    (∀ w, w ∈ T ↔ aux_sym_81 φ w = v) ∧ ∑ w ∈ T, aux_sym_204 φ w = aux_sym_332 φ := by
  obtain ⟨_, _, -⟩ := aux_lem_2941 (v.aux_lem_29045 (u := v.aux_sym_4795) (by simp))
  obtain ⟨p, hp⟩ := v.eq_of_alg_hom_lem_77 (aux_sym_5914 v.aux_sym_4795) fun b =>
    v.aux_lem_10932 (v.aux_sym_6017.2 (by simp)) b.2
  simpa only [← hp] using finset_sum_iff_of_alg_hom_lem φ (aux_sym_5914 v.aux_sym_4795) p

theorem aux_lem_6398 (φ : E →ₐ[k] L) (v : aux_sym_9762 k E) : {w | aux_sym_81 φ w = v}.Finite := let ⟨T, h, _⟩ := aux_lem_28257 φ v; T.finite_toSet.subset fun w hw => (h w).2 hw


def aux_sym_124 (φ : E →ₐ[k] L) (v : aux_sym_9762 k E) : Finset (aux_sym_9762 k L) := (aux_lem_6398 φ v).toFinset
@[simp] theorem aux_iff_lem_755 {φ : E →ₐ[k] L} {v : aux_sym_9762 k E} {w : aux_sym_9762 k L} : w ∈ aux_sym_124 φ v ↔ aux_sym_81 φ w = v := by
  simp [aux_sym_124]

theorem sum_lem_28 (φ : E →ₐ[k] L) (v : aux_sym_9762 k E) : ∑ w ∈ aux_sym_124 φ v, aux_sym_204 φ w = aux_sym_332 φ := by
  obtain ⟨T, h, h'⟩ := aux_lem_28257 φ v
  rwa [show aux_sym_124 φ v = T from Finset.ext fun w => aux_iff_lem_755.trans (h w).symm]

theorem aux_surjective_lem_26 (φ : E →ₐ[k] L) : Function.Surjective (aux_sym_81 φ) := fun v =>
  let ⟨w, hw, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_lem_28 φ v).trans_ne (lt_of_alg_hom_lem_17 φ).ne')
  ⟨w, aux_iff_lem_755.1 hw⟩


omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_lem_11441 {t : Φ} (ht : Transcendental k t) (h : k⟮t⟯ = ⊤) : AuxNs699 k Φ :=
  ⟨t, ht, h ▸ Module.finite_of_finrank_eq_succ IntermediateField.finrank_top⟩

open scoped algebraAdjoinAdjoin in
theorem finset_sum_lem_13 (u : Φ) : ∃ T : Finset (aux_sym_9762 k Φ),
    (∀ v, v ∈ T ↔ 0 < v.aux_sym_61 u) ∧ ∑ v ∈ T, v.aux_sym_61 u = aux_sym_377 k u := by
  by_cases hu : IsAlgebraic k u
  · refine ⟨∅, fun v => iff_of_false (by simp) fun h => v.aux_lem_29045 h.ne' hu, ?_⟩
    rw [aux_sym_377, Module.finrank_of_not_finite fun h => ?_]
    · rfl
    obtain ⟨t, ht, -⟩ := AuxNs699.out (k := k) (Φ := Φ)
    have := adjoin.finiteDimensional hu.isIntegral
    have := Module.Finite.trans (R := k) k⟮u⟯ Φ
    exact ht (IsAlgebraic.of_finite k t)
  have : AuxNs699 k k⟮u⟯ := aux_lem_11441 (t := AdjoinSimple.gen k u) (fun h => hu h.algebraMap)
    (lift_injective k⟮u⟯ ((lift_adjoin_simple k k⟮u⟯ _).trans (lift_top k k⟮u⟯).symm))
  have := aux_lem_13486 (k := k) u
  let x : Algebra.adjoin k {u} := ⟨u, Algebra.self_mem_adjoin_singleton k u⟩
  have hx : Prime x := by
    convert (MulEquiv.prime_iff (Polynomial.algEquivOfTranscendental k u hu)).2 Polynomial.prime_X
    exact (Polynomial.aeval_X x).symm
  let p : IsDedekindDomain.HeightOneSpectrum (Algebra.adjoin k {u}) :=
    ⟨Ideal.span {x}, (Ideal.span_singleton_prime hx.ne_zero).2 hx, by simpa using hx.ne_zero⟩
  have h : ∀ c : k, algebraMap k k⟮u⟯ c ∈ (algebraMap (Algebra.adjoin k {u}) k⟮u⟯).range :=
    fun c => ⟨algebraMap k _ c, rfl⟩
  obtain ⟨T, h1, h2⟩ := finset_sum_iff_of_alg_hom_lem k⟮u⟯.val h p
  have h3 : ∀ v ∈ T, v.aux_sym_61 u = aux_sym_204 k⟮u⟯.val v := fun v aux_sym_6589 => by
    refine (aux_eq_lem_12350 k⟮u⟯.val v (algebraMap _ _ x)).trans ?_
    rw [(h1 v).1 aux_sym_6589, aux_sym_9762.aux_sym_61, show (valuationAlgHomDef h p).val (algebraMap _ _ x) = _ from
      (p.valuation_of_algebraMap x).trans (p.intValuation_singleton hx.ne_zero rfl)]
    simp
  refine ⟨T, fun v => ⟨fun aux_sym_6589 => h3 v aux_sym_6589 ▸ Nat.cast_pos.2 (lt_of_alg_hom_lem_26 _ v), fun aux_sym_6589 => (h1 v).2 ?_⟩, by
    rw [Finset.sum_congr rfl h3, ← Nat.cast_sum, h2, aux_sym_332, fieldRange_val, aux_sym_377]⟩
  obtain ⟨P, hP⟩ := (aux_sym_81 k⟮u⟯.val v).eq_of_alg_hom_lem_77 h fun b => (iff_of_alg_hom_lem_22 _ v _).1
    (v.aux_lem_10932 (v.aux_sym_6017.2 (Or.inr aux_sym_6589.le)) (isIntegral_algebraMap (x := b)))
  have h4 := (iff_of_alg_hom_lem_34 k⟮u⟯.val v (algebraMap _ _ x)).1 (v.aux_sym_6017.2 (Or.inr aux_sym_6589))
  rw [hP, aux_sym_9762.aux_iff_lem_631] at h4
  rw [hP, IsDedekindDomain.HeightOneSpectrum.ext (p.isMaximal.eq_of_le P.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 ((P.valuation_lt_one_iff_mem x).1 h4)))]

theorem aux_ne_zero_lem_172 (u : Φ) : {v : aux_sym_9762 k Φ | v.aux_sym_61 u ≠ 0}.Finite := by
  obtain ⟨T, h, -⟩ := finset_sum_lem_13 (k := k) u
  obtain ⟨T', h', -⟩ := finset_sum_lem_13 (k := k) u⁻¹
  refine (T.finite_toSet.union T'.finite_toSet).subset fun v aux_sym_6589 => ?_
  simpa [h, h'] using (lt_or_gt_of_ne aux_sym_6589).symm

theorem sum_eq_lem_78 (u : Φ) : ∑ᶠ v : aux_sym_9762 k Φ, max (v.aux_sym_61 u) 0 = aux_sym_377 k u := by
  obtain ⟨T, h, h'⟩ := finset_sum_lem_13 (k := k) u
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v aux_sym_6589 => (h v).2 (by simpa using aux_sym_6589), ← h']
  exact Finset.sum_congr rfl fun v aux_sym_6589 => max_eq_left ((h v).1 aux_sym_6589).le

theorem sum_eq_lem_668 (u : Φ) : ∑ᶠ v : aux_sym_9762 k Φ, max (-v.aux_sym_61 u) 0 = aux_sym_377 k u := by
  have h : ∀ u : Φ, k⟮u⁻¹⟯ ≤ k⟮u⟯ := fun u =>
    adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k u))
  have h1 := sum_eq_lem_78 (k := k) u⁻¹
  rw [aux_sym_377, le_antisymm (h u) (by simpa using h u⁻¹)] at h1
  simpa only [aux_sym_9762.aux_eq_lem_15486, aux_sym_377] using h1

theorem aux_lem_24102 (u : Φ) : Function.HasFiniteSupport fun v : aux_sym_9762 k Φ => max (v.aux_sym_61 u) 0 :=
  (aux_ne_zero_lem_172 u).subset fun v aux_sym_6589 h => aux_sym_6589 (by simp [h])
theorem aux_lem_2900 (u : Φ) : Function.HasFiniteSupport fun v : aux_sym_9762 k Φ => max (-v.aux_sym_61 u) 0 :=
  (aux_ne_zero_lem_172 u).subset fun v aux_sym_6589 h => aux_sym_6589 (by simp [h])
theorem sum_eq_zero_lem_40 (u : Φ) : ∑ᶠ v : aux_sym_9762 k Φ, v.aux_sym_61 u = 0 := by
  rw [← sub_self (aux_sym_377 k u : ℤ)]
  nth_rw 1 [← sum_eq_lem_78]
  rw [← sum_eq_lem_668, ← finsum_sub_distrib (aux_lem_24102 u) (aux_lem_2900 u)]
  exact finsum_congr fun v => by omega


variable {ι : Type} [Fintype ι]
omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_sym_9762.aux_lem_13899 (v : aux_sym_9762 k Φ) (y : ι → Φ) (i : ι) : v.aux_sym_10637 (y i) (v.aux_decl_853 y) := by
  rw [aux_sym_9762.aux_sym_10637, aux_sym_9762.aux_decl_853, neg_neg]
  exact (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ i)).trans le_exp_log

omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_sym_9762.aux_ne_zero_lem_939 (v : aux_sym_9762 k Φ) {y : ι → Φ} (hy : y ≠ 0) : ∃ i, y i ≠ 0 ∧ v.aux_sym_61 (y i) = v.aux_decl_853 y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ ⟨j, Finset.mem_univ j⟩ fun i => v.val (y i)
  refine ⟨i, fun h => hj ?_, by rw [aux_sym_9762.aux_decl_853, hi, aux_sym_9762.aux_sym_61]⟩
  simpa [h] using (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ j)).trans_eq hi

omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_sym_9762.aux_eq_lem_15894 (v : aux_sym_9762 k Φ) {y : ι → Φ} (hy : y ≠ 0) {c : Φ} (hc : c ≠ 0) :
    v.aux_decl_853 (c • y) = v.aux_sym_61 c + v.aux_decl_853 y := by
  obtain ⟨i, h1, h2⟩ := v.aux_ne_zero_lem_939 hy
  obtain ⟨j, h3, h4⟩ := v.aux_ne_zero_lem_939 (smul_ne_zero hc hy)
  have h5 := (v.aux_iff_lem_29 (mul_ne_zero hc h1)).1 (v.aux_lem_13899 (c • y) i)
  have aux_sym_10106 := (v.aux_iff_lem_29 h3).1 ((v.aux_lem_9524 c).mul (v.aux_lem_13899 y j))
  rw [v.aux_lem_136 hc h1] at h5
  omega

omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_eq_zero_lem_1162 (v : aux_sym_9762 k Φ) : v.aux_decl_853 (0 : ι → Φ) = 0 := by
  rw [aux_sym_9762.aux_decl_853, (Finset.sup_eq_bot_iff (fun i => v.val ((0 : ι → Φ) i)) _).2
    fun i _ => map_zero v.val]
  rfl
theorem aux_ne_zero_lem_100 (y : ι → Φ) : {v : aux_sym_9762 k Φ | v.aux_decl_853 y ≠ 0}.Finite := by
  by_cases hy : y = 0
  · simp [hy, aux_eq_zero_lem_1162]
  exact (Set.finite_iUnion fun i => aux_ne_zero_lem_172 (y i)).subset fun v aux_sym_6589 =>
    let ⟨i, _, h⟩ := v.aux_ne_zero_lem_939 hy; Set.mem_iUnion.2 ⟨i, h.trans_ne aux_sym_6589⟩

theorem aux_lem_18739 (y : ι → Φ) (c : Φ) : Function.HasFiniteSupport fun v : aux_sym_9762 k Φ => v.aux_sym_61 c - v.aux_decl_853 y :=
  ((aux_ne_zero_lem_172 c).union (aux_ne_zero_lem_100 y)).subset (Function.support_sub _ _)
theorem sum_eq_lem_386 (y : ι → Φ) (c : Φ) : ht k y = ∑ᶠ v : aux_sym_9762 k Φ, (v.aux_sym_61 c - v.aux_decl_853 y) := by
  rw [finsum_sub_distrib (aux_ne_zero_lem_172 c) (aux_ne_zero_lem_100 y), sum_eq_zero_lem_40, ht, finsum_neg_distrib, zero_sub]
theorem aux_eq_lem_14797 (y : ι → Φ) {c : Φ} (hc : c ≠ 0) : ht k (c • y) = ht k y := by
  by_cases hy : y = 0
  · simp [hy]
  rw [sum_eq_lem_386 _ c, ht]
  exact finsum_congr fun v => by rw [v.aux_eq_lem_15894 hy hc]; ring

theorem aux_sym_6339 (y : ι → Φ) : 0 ≤ ht k y := by
  by_cases hy : y = 0
  · simp [hy, ht, aux_eq_zero_lem_1162]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact sum_eq_lem_386 (k := k) y (y i) ▸ finsum_nonneg fun v => sub_nonneg.2 ((v.aux_iff_lem_29 hi).1 (v.aux_lem_13899 y i))

theorem of_alg_hom_lem_134 (φ : E →ₐ[k] L) {f : aux_sym_9762 k E → ℤ} (hf : Function.HasFiniteSupport f) :
    Function.HasFiniteSupport fun w => aux_sym_204 φ w * f (aux_sym_81 φ w) :=
  (Set.Finite.preimage' hf fun v _ => aux_lem_6398 φ v).subset fun _ hw => right_ne_zero_of_mul hw
theorem sum_eq_of_alg_hom_lem_9 (φ : E →ₐ[k] L) {f : aux_sym_9762 k E → ℤ} (hf : Function.HasFiniteSupport f) :
    ∑ᶠ w, aux_sym_204 φ w * f (aux_sym_81 φ w) = aux_sym_332 φ * ∑ᶠ v, f v := by
  classical
  rw [finsum_eq_sum f hf, finsum_eq_sum_of_support_subset (s := hf.toFinset.biUnion (aux_sym_124 φ)) _
    fun w hw => Finset.mem_biUnion.2 ⟨_, hf.mem_toFinset.2 (right_ne_zero_of_mul hw), aux_iff_lem_755.2 rfl⟩,
    Finset.sum_biUnion fun v _ v' _ h =>
      Finset.disjoint_left.2 fun w h1 h2 => h ((aux_iff_lem_755.1 h1).symm.trans (aux_iff_lem_755.1 h2)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_lem_28 φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [aux_iff_lem_755.1 hw]
theorem aux_le_lem_515 {y : ι → Φ} {u : Φ} {j : ι}
    (h : u ≠ 0 → y j ≠ 0 ∧ ∀ v : aux_sym_9762 k Φ, v.aux_sym_61 u < 0 → v.aux_decl_853 y ≤ v.aux_sym_61 (y j) + v.aux_sym_61 u) :
    (aux_sym_377 k u : ℤ) ≤ ht k y := by
  rw [← sum_eq_lem_668]
  by_cases hu : u = 0
  · simpa [hu] using aux_sym_6339 y
  rw [sum_eq_lem_386 _ (y j)]
  refine finsum_le_finsum (aux_lem_2900 u) (aux_lem_18739 _ _) fun v => ?_
  have := (h hu).2 v
  have := (v.aux_iff_lem_29 (h hu).1).1 (v.aux_lem_13899 y j)
  simp only
  omega
theorem aux_eq_lem_6672 (φ : E →ₐ[k] L) (y : ι → E) : ht k (fun i => φ (y i)) = aux_sym_332 φ * ht k y := by
  by_cases hy : y = 0
  · rw [hy, show (fun i => φ ((0 : ι → E) i)) = 0 from funext fun _ => map_zero φ]
    simp [ht, aux_eq_zero_lem_1162]
  rw [ht, ht, ← sum_eq_of_alg_hom_lem_9 φ ((aux_ne_zero_lem_100 y).subset fun v aux_sym_6589 => neg_ne_zero.1 aux_sym_6589)]
  refine finsum_congr fun w => ?_
  obtain ⟨i, h1, h2⟩ := (aux_sym_81 φ w).aux_ne_zero_lem_939 hy
  obtain ⟨j, h3, h4⟩ := w.aux_ne_zero_lem_939 (y := fun i => φ (y i)) fun h => h1 (by simpa using congrFun h i)
  have h5 := (w.aux_iff_lem_29 ((map_ne_zero φ).2 h1)).1 (w.aux_lem_13899 (fun i => φ (y i)) i)
  have aux_sym_10106 := (w.aux_iff_lem_29 h3).1 ((iff_of_alg_hom_lem_15 φ w _ _).2 ((aux_sym_81 φ w).aux_lem_13899 y j))
  rw [aux_eq_lem_12350, h2] at h5
  linarith

theorem aux_le_lem_6376 (y : ι → Φ) (i j : ι) : (aux_sym_377 k (y i / y j) : ℤ) ≤ ht k y := aux_le_lem_515 fun h =>
  let ⟨hi, hj⟩ := div_ne_zero_iff.1 h
  ⟨hj, fun v _ => by simpa [v.aux_eq_lem_10546 hi hj] using (v.aux_iff_lem_29 hi).1 (v.aux_lem_13899 y i)⟩

theorem sum_le_lem_119 (y : ι → Φ) {j : ι} (hj : y j ≠ 0) : ht k y ≤ ∑ i, (aux_sym_377 k (y i / y j) : ℤ) := by
  simp only [← sum_eq_lem_668]
  rw [sum_eq_lem_386 _ (y j), sum_finsum_comm _ _ fun i _ => aux_lem_2900 (y i / y j)]
  refine finsum_le_finsum (aux_lem_18739 _ _) ((Set.finite_iUnion fun i => aux_lem_2900 (y i / y j)).subset
    fun v aux_sym_6589 => let ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_6589; Set.mem_iUnion.2 ⟨i, h⟩)
    fun v => ?_
  obtain ⟨i, h1, h2⟩ := v.aux_ne_zero_lem_939 (y := y) fun h => hj (congrFun h j)
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => max (-v.aux_sym_61 (y i / y j)) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_univ i))
  simp [v.aux_eq_lem_10546 h1 hj, h2]

theorem le_of_sum_lem_3 {n : ℕ} (a : Fin (n + 1) → Φ) (ha : a ≠ 0) (u : Φ) (h : ∑ i, a i * u ^ (i : ℕ) = 0) :
    (aux_sym_377 k u : ℤ) ≤ ht k a := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (a · ≠ 0)) id
    (let ⟨i, hi⟩ := Function.ne_iff.1 ha; ⟨i, by simpa using hi⟩)
  have a0 := (Finset.mem_filter.1 hj).2
  refine aux_le_lem_515 fun hu => ⟨a0, fun v aux_sym_6589 => ?_⟩
  have h1 : v.aux_sym_10637 (a j * u ^ (j : ℕ)) (v.aux_decl_853 a + ((j : ℕ) - 1) * v.aux_sym_61 u) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_eq_zero_iff_eq_neg] at h
    refine h ▸ (aux_sym_9762.aux_sym_10637.aux_sym_39 fun i hi => ?_).aux_sym_191
    by_cases h0 : a i = 0
    · simp [h0]
    have : (i : ℕ) < j := lt_of_le_of_ne (α := Fin (n + 1)) (hmax i (by simpa using h0))
      (Finset.ne_of_mem_erase hi)
    exact ((v.aux_lem_13899 a i).mul ((v.aux_lem_9524 u).pow i)).mono
      (add_le_add le_rfl (mul_le_mul_of_nonpos_right (by omega) aux_sym_6589.le))
  rw [v.aux_iff_lem_29 (mul_ne_zero a0 (pow_ne_zero _ hu)), v.aux_lem_136 a0 (pow_ne_zero _ hu), v.aux_lem_108] at h1
  linarith

theorem aux_eq_lem_6136 (y : ι → Φ) {b : ι} (hb : y b = 1) : ∃ c : ι → k,
    (∀ v : aux_sym_9762 k Φ, v.aux_decl_853 y = min (v.aux_sym_61 (∑ i, c i • y i)) 0) ∧ (aux_sym_377 k (∑ i, c i • y i) : ℤ) = ht k y := by
  classical
  have := (aux_ne_zero_lem_100 (k := k) y).to_subtype
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun v : {v : aux_sym_9762 k Φ | v.aux_decl_853 y ≠ 0} => (⟨⟨⟨{u | v.1.aux_sym_10637 u (v.1.aux_decl_853 y + 1)}, aux_sym_9762.aux_sym_10637.add⟩,
      v.1.aux_sym_9741 _⟩, fun c _ h => h.smul c⟩ : Submodule k Φ).comap (Fintype.linearCombination k y))
    fun v h => by
      obtain ⟨i, h1, h2⟩ := v.1.aux_ne_zero_lem_939 (y := y) fun h => by simpa [hb] using congrFun h b
      have h3 : v.1.aux_sym_10637 (Fintype.linearCombination k y (Pi.single i 1)) _ := h.ge trivial
      rw [Fintype.linearCombination_apply_single, one_smul, v.1.aux_iff_lem_29 h1] at h3
      omega
  have key : ∀ v : aux_sym_9762 k Φ, v.aux_decl_853 y = min (v.aux_sym_61 (∑ i, c i • y i)) 0 := fun v => by
    have h1 := v.aux_sym_6017.1 (aux_sym_9762.aux_sym_10637.aux_sym_39 (s := Finset.univ) fun i _ => (v.aux_lem_13899 y i).smul (c i))
    have h2 : v.aux_decl_853 y ≤ 0 := by simpa [hb, v.aux_sym_6017] using v.aux_lem_13899 y b
    by_cases h : v.aux_decl_853 y = 0
    · rcases h1 with h1 | h1
      · simp [h, h1]
      · omega
    · have h3 : ¬ v.aux_sym_10637 (∑ i, c i • y i) (v.aux_decl_853 y + 1) := hc ⟨v, h⟩
      rw [v.aux_sym_6017, not_or] at h3
      have := h1.resolve_left h3.1
      omega
  exact ⟨c, key, (sum_eq_lem_668 _).symm.trans (finsum_congr fun v => by rw [key]; omega)⟩


end
end AuxNs
