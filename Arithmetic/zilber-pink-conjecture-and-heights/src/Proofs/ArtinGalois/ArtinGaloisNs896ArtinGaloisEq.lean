import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94
import Proofs.ArtinGalois.ComplexAnalyticNs108PrimeLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896
open NumberField Module
open E (AlgClosureLoc10 PolynomialRingsMapsNs)
open Cardinal

theorem artin_galois_eq_lem_5768 {R K L : Type} [Field R] [Countable R] [Field K] [Field L] [Algebra R K]
    [IsAlgClosed K] [IsAlgClosed L] (hK : ℵ₀ < #K) (hKL : #K = #L) (f : R →+* L) :
    ∃ σ : K ≃+* L, ∀ x, σ (algebraMap R K x) = f x := by
  let _ : Algebra R L := f.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 (algebraMap R K).injective
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 (algebraMap R L).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have h1 : #K = #s := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 hK
  have h2 : #L = #t := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    Cardinal.mk_le_aleph0 (hKL ▸ hK)
  obtain ⟨e⟩ := Cardinal.eq.1 (h1.symm.trans (hKL.trans h2))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let g : Algebra.adjoin R (Set.range ((↑) : s → K)) ≃ₐ[R] Algebra.adjoin R (Set.range ((↑) : t → L)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K L g.toRingEquiv, fun x => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap K L g.toRingEquiv (algebraMap R _ x)
  rw [← IsScalarTower.algebraMap_apply] at h
  rw [h]
  show algebraMap _ L (g (algebraMap R _ x)) = f x
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  rfl

theorem finrank_eq_lem_182 (k : AlgClosureLoc10) [NumberField k] : Countable k :=
  (Module.finBasis ℚ k).equivFun.injective.countable

theorem finrank_eq_lem_56 (k : AlgClosureLoc10) [NumberField k] : (IsPolynomialRingsEqPred380 k).index = finrank ℚ k := by
  have := finrank_eq_lem_182 k
  let F : LinearRecurrenceNs94 → (k →ₐ[ℚ] ℂ) := fun σ => ((σ : ℂ →+* ℂ).toRatAlgHom).comp (IsScalarTower.toAlgHom ℚ k ℂ)
  have hF : ∀ a b : LinearRecurrenceNs94, F a = F b ↔ a⁻¹ * b ∈ IsPolynomialRingsEqPred380 k := by
    intro a b
    show F a = F b ↔ a⁻¹ * b ∈ fixingSubgroup LinearRecurrenceNs94 (k : Set ℂ)
    rw [mem_fixingSubgroup_iff]
    constructor
    · intro h y hy
      have h' : a y = b y := AlgHom.congr_fun h ⟨y, hy⟩
      show a.symm (b y) = y
      rw [← h', a.symm_apply_apply]
    · intro h
      ext y
      have h' : a.symm (b y) = y := h y y.2
      show a y = b y
      exact (congrArg a h').symm.trans (a.apply_symm_apply _)
  have hsurj : Function.Surjective F := by
    intro φ
    obtain ⟨σ, hσ⟩ := artin_galois_eq_lem_5768 (R := k) (K := ℂ) (L := ℂ)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl φ.toRingHom
    exact ⟨σ, AlgHom.ext fun y => hσ y⟩
  let e : LinearRecurrenceNs94 ⧸ IsPolynomialRingsEqPred380 k ≃ (k →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective (Quotient.lift F fun a b h => (hF a b).2 (QuotientGroup.leftRel_apply.1 h))
      ⟨fun x y => Quotient.inductionOn₂ x y fun a b h => QuotientGroup.eq.2 ((hF a b).1 h),
       fun φ => let ⟨σ, h⟩ := hsurj φ; ⟨QuotientGroup.mk σ, h⟩⟩
  rw [Subgroup.index, Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

def artinGaloisDef_1210 : LinearRecurrenceNs94 →* (ℂ ≃ₐ[ℚ] ℂ) where
  toFun σ := RingEquiv.toRatAlgEquiv σ
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

abbrev artinGaloisDef_320 (k : AlgClosureLoc10) : AlgClosureLoc10 := IntermediateField.normalClosure ℚ k ℂ

instance h_step_hyp_30750 (k : AlgClosureLoc10) [FiniteDimensional ℚ k] : Normal ℚ (artinGaloisDef_320 k) :=
  (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := k) (L := ℂ)
    fun _ => IsAlgClosed.splits _).normal

def artinGaloisDef_1356 (k : AlgClosureLoc10) [FiniteDimensional ℚ k] : LinearRecurrenceNs94 →* (artinGaloisDef_320 k ≃ₐ[ℚ] artinGaloisDef_320 k) :=
  (AlgEquiv.restrictNormalHom (artinGaloisDef_320 k)).comp artinGaloisDef_1210

theorem artin_galois_eq_lem_9510 (k : AlgClosureLoc10) [FiniteDimensional ℚ k] (σ : LinearRecurrenceNs94) (x : artinGaloisDef_320 k) :
    ((artinGaloisDef_1356 k σ x : artinGaloisDef_320 k) : ℂ) = σ x :=
  AlgEquiv.restrictNormalHom_apply (artinGaloisDef_320 k) (artinGaloisDef_1210 σ) x

theorem artin_galois_exists_lem_982 (c₁ e : ℕ) : ∃ C : ℕ, 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have h_step_hyp_13280 := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have h_le_hyp_118 : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
  have h5 : 5 + 4 ^ t ≤ 2 ^ (2 * t + 1) := by
    have : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  refine ⟨4 ^ t, by omega, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ A := by linarith
  calc ((5 + 4 ^ t : ℕ) : ℝ) ^ c₁ * A ^ e ≤ ((2 : ℝ) ^ (2 * t + 1)) ^ c₁ * A ^ e := by
        gcongr; exact_mod_cast h5
    _ ≤ (A ^ (2 * t + 1)) ^ c₁ * A ^ e := by gcongr
    _ = A ^ ((2 * t + 1) * c₁ + e) := by rw [← pow_mul, ← pow_add]
    _ ≤ A ^ (4 ^ t) := pow_le_pow_right₀ hA1 hC

theorem artin_galois_iff_lem_644 (k : AlgClosureLoc10) [FiniteDimensional ℚ k] (N : Subgroup LinearRecurrenceNs94) :
    ∃ L : AlgClosureLoc10, ∀ x, x ∈ L ↔ x ∈ artinGaloisDef_320 k ∧ ∀ σ ∈ N, σ x = x := by
  refine ⟨(IntermediateField.fixedField (N.map (artinGaloisDef_1356 k))).map (artinGaloisDef_320 k).val, fun x => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 h
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact ⟨y.2, fun σ hσ => (artin_galois_eq_lem_9510 k σ y).symm.trans (congrArg Subtype.val (hy _ ⟨σ, hσ, rfl⟩))⟩
  · rintro ⟨hx, hfix⟩
    refine (IntermediateField.mem_map _).2 ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    rintro f ⟨σ, hσ, rfl⟩
    exact Subtype.ext ((artin_galois_eq_lem_9510 k σ _).trans (hfix σ hσ))

theorem artin_galois_mem_lem_572 (k : AlgClosureLoc10) [FiniteDimensional ℚ k] (N : Subgroup LinearRecurrenceNs94) (h_le_hyp_13218 : IsPolynomialRingsEqPred380 k ≤ N) (ρ : LinearRecurrenceNs94)
    (hρ : ∀ x ∈ artinGaloisDef_320 k, (∀ σ ∈ N, σ x = x) → ρ x = x) : ρ ∈ N := by
  have h1 : artinGaloisDef_1356 k ρ ∈ IntermediateField.fixingSubgroup
      (IntermediateField.fixedField (N.map (artinGaloisDef_1356 k))) := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    apply Subtype.ext
    rw [artin_galois_eq_lem_9510]
    exact hρ x x.2 fun σ hσ => (artin_galois_eq_lem_9510 k σ x).symm.trans (congrArg Subtype.val (hx _ ⟨σ, hσ, rfl⟩))
  rw [IntermediateField.fixingSubgroup_fixedField] at h1
  obtain ⟨n, hn, h_mem_hyp_1690⟩ := Subgroup.mem_map.1 h1
  have h2 : n⁻¹ * ρ ∈ N := h_le_hyp_13218 ((mem_fixingSubgroup_iff LinearRecurrenceNs94).2 fun y hy => by
    have h_step_hyp_10622 : y ∈ artinGaloisDef_320 k := IntermediateField.le_normalClosure k hy
    have e1 := artin_galois_eq_lem_9510 k n ⟨y, h_step_hyp_10622⟩
    have e2 := artin_galois_eq_lem_9510 k ρ ⟨y, h_step_hyp_10622⟩
    rw [h_mem_hyp_1690] at e1
    show n.symm (ρ y) = y
    rw [← e2, e1, n.symm_apply_apply])
  simpa using N.mul_mem hn h2

theorem galois_prop_lem_4 {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (H : Subgroup (E ≃ₐ[F] E)) : IsGalois (IntermediateField.fixedField H) E := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [← Nat.card_congr (IntermediateField.fixingSubgroupEquiv (IntermediateField.fixedField H)).toEquiv,
    IntermediateField.fixingSubgroup_fixedField, IntermediateField.finrank_fixedField_eq_card]

def artinGaloisDef_524 {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) :
    E ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers g)] E :=
  AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x => by
    have := x.2
    rw [IntermediateField.mem_fixedField_iff] at this
    exact this g (Subgroup.mem_zpowers g)

theorem artin_galois_eq_lem_7290 {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) (x : E) :
    artinGaloisDef_524 g x = g x := rfl

theorem artin_galois_eq_lem_9308 (h_le_hyp_9776 : PolynomialRingsMapsNs) (h_step_hyp_42366 : ArtinGaloisNs1064.IsValIffPred16) (hD : _root_.MatrixLinearNs2372.ComplexAnalyticNs108.IsTotDegExistsPred4) (hR : _root_.MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred) : FinrankSubmoduleStruct2 := by
  classical
  obtain ⟨c₁, hc₁⟩ := h_le_hyp_9776
  obtain ⟨c₂, hc₂⟩ := hD
  obtain ⟨C, val_fld_3622, hCA⟩ := artin_galois_exists_lem_982 c₁ ((c₂ + 2) * c₁)
  refine ⟨C, fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, h_le_hyp_13218⟩ := hO
  have matrix_linear_eq_lem_14132 : NumberField k := ⟨⟩
  obtain ⟨L, polynomial_rings_mem_lem_364⟩ := artin_galois_iff_lem_644 k N
  have h_step_hyp_54414 : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((polynomial_rings_mem_lem_364 y).1 hy).2 σ hσ
  have h_eq_hyp_9294 : L ≤ artinGaloisDef_320 k := fun y hy => ((polynomial_rings_mem_lem_364 y).1 hy).1
  have h_step_hyp_39566 : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion h_eq_hyp_9294).toLinearMap
      fun a b h => (IntermediateField.inclusion h_eq_hyp_9294).toRingHom.injective h
  have h_le_hyp_7124 : NumberField L := ⟨⟩
  have h_ne_zero_hyp_354 : N ≤ IsPolynomialRingsEqPred380 L := fun σ hσ => (mem_fixingSubgroup_iff LinearRecurrenceNs94).2 fun y hy => h_step_hyp_54414 σ hσ y hy
  have val_fld_4070 : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le h_le_hyp_13218
    rw [finrank_eq_lem_56 k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le h_ne_zero_hyp_354
    rw [finrank_eq_lem_56 L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero val_fld_4070) this
  have h_step_hyp_54812 : ∀ (σ : LinearRecurrenceNs94) (x : ℂ), x ∈ artinGaloisDef_320 k → σ x ∈ artinGaloisDef_320 k := fun σ x hx =>
    (artin_galois_eq_lem_9510 k σ ⟨x, hx⟩) ▸ (artinGaloisDef_1356 k σ ⟨x, hx⟩).2
  have h_mem_hyp_3380 : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨h_step_hyp_48178, hfix⟩ := (polynomial_rings_mem_lem_364 x).1 hx
    refine (polynomial_rings_mem_lem_364 _).2 ⟨h_step_hyp_54812 _ _ h_step_hyp_48178, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let matrix_linear_iff_lem_150 : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, h_mem_hyp_3380 x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : LinearRecurrenceNs94))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : LinearRecurrenceNs94) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : LinearRecurrenceNs94))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : LinearRecurrenceNs94) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := matrix_linear_iff_lem_150.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have h_step_hyp_41162 : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let MvpolyPolyStruct378 := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have h_step_hyp_36840 : NumberField MvpolyPolyStruct378 := ⟨⟩
  have h_eq_hyp_8870 : IsGalois MvpolyPolyStruct378 L := galois_prop_lem_4 _
  let σ : L ≃ₐ[MvpolyPolyStruct378] L := artinGaloisDef_524 σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨h_step_hyp_29208, h_step_hyp_6874⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have h_iff_hyp_4 : ∀ b, b ∈ h_step_hyp_29208 ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [h_step_hyp_6874, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ h_step_hyp_29208, b := ⟨_, rfl⟩
  have core_arithmetic_exists_lem_828 : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ h_step_hyp_29208, b := Finset.prod_pos fun b hb => ((h_iff_hyp_4 b).1 hb).2.1
  have h_ne_zero_hyp_844 : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr core_arithmetic_exists_lem_828) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, h_coeff_sum_eq_hyp_2, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := hc₁ MvpolyPolyStruct378 L σ r' h_ne_zero_hyp_844
  have h_discr_prod_mem_hyp : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ h_step_hyp_29208, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans h_discr_prod_mem_hyp)
  obtain ⟨v, h_mvpoly_poly_ne_zero_hyp_6, core_arithmetic_eq_lem_15176, -, -⟩ := h_step_hyp_42366 MvpolyPolyStruct378 L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm h_coeff_sum_eq_hyp_2
  have hρ : τ⁻¹ * v.σ ∈ N := artin_galois_mem_lem_572 k N h_le_hyp_13218 _ fun x h_step_hyp_48178 hfix => by
    have hxL : x ∈ L := (polynomial_rings_mem_lem_364 x).2 ⟨h_step_hyp_48178, hfix⟩
    have e' : v.σ x = τ x := (core_arithmetic_eq_lem_15176 ⟨x, hxL⟩).trans (h_step_hyp_41162 ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have h_sum_eq_zero_hyp : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨h_mem_hyp_1646, h_has_deriv_hyp_8, -⟩ := hℓ
    refine ⟨h_mem_hyp_1646, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, coeff_ne_zero_of_val_lem⟩ := hR L ℓ h_mem_hyp_1646 (Int.natCast_dvd.2 h_has_deriv_hyp_8)
    exact coeff_ne_zero_of_val_lem (h_step_hyp_54414 σ' (hU ℓ O σ' h_mem_hyp_1646 hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have h_ne_zero_hyp_398 : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg h_sum_eq_zero_hyp fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (h_ne_zero_hyp_398 ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 h_ne_zero_hyp_398)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have h_log_le_hyp_756 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have h_lt_hyp_1266 : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have h_log_le_hyp_918 : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have h_le_hyp_9962 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have h_log_le_hyp_1004 : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_diff_hyp_84 : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans h_log_le_hyp_918) hS0 (by positivity)
  have h_log_le_hyp_800 : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have h_log_hyp_304 : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ h_step_hyp_29208, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ h_step_hyp_29208, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have polynomial_rings_not_lem_24 : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have convexMeasureDef_106 : ∀ b ∈ h_step_hyp_29208, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((h_iff_hyp_4 b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 polynomial_rings_not_lem_24) (Finset.prod_ne_zero_iff.2 convexMeasureDef_106), Real.log_mul n1 polynomial_rings_not_lem_24,
      Real.log_prod convexMeasureDef_106]
  have h_sum_hyp_226 : ∑ b ∈ h_step_hyp_29208, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ h_step_hyp_29208, Real.log b ≤ ∑ b ∈ h_step_hyp_29208, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((h_iff_hyp_4 b).1 hb).2.1) ((h_iff_hyp_4 b).1 hb).2.2
      _ = h_step_hyp_29208.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_6874 ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_9962)
  have h_eq_hyp_2550 : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have h_step_hyp_20274 : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have h_le_hyp_13944 : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left h_log_le_hyp_1004 (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_9962) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left h_le_hyp_13944 (Nat.cast_nonneg _)
  have h_step_hyp_47926 : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [h_log_hyp_304]
    push_cast
    nlinarith
  have h_lt_hyp_1542 : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := supp_coeff_le_of_mvpoly_poly_lem_80
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ h_lt_hyp_1542 h_step_hyp_47926 _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, h_mvpoly_poly_ne_zero_hyp_6, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ h_step_hyp_29208, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((h_iff_hyp_4 p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩

end PureShimura.ArtinGaloisNs896
