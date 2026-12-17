import Mathlib
import Proofs.Galois.GaloisIntermediateFieldNumberField56
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly29

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065
open NumberField Module
open E (AuxStruct297 aux_sym_8136)
open Cardinal

theorem ring_hom_alg_hom_eq_lem_29 {R K L : Type} [Field R] [Countable R] [Field K] [Field L] [Algebra R K]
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

theorem of_number_field_lem_50 (k : AuxStruct297) [NumberField k] : Countable k :=
  (Module.finBasis ℚ k).equivFun.injective.countable

theorem finrank_eq_of_number_field_lem_2 (k : AuxStruct297) [NumberField k] : (aux_sym_2949 k).index = finrank ℚ k := by
  have := of_number_field_lem_50 k
  let F : aux_sym_5908 → (k →ₐ[ℚ] ℂ) := fun σ => ((σ : ℂ →+* ℂ).toRatAlgHom).comp (IsScalarTower.toAlgHom ℚ k ℂ)
  have hF : ∀ a b : aux_sym_5908, F a = F b ↔ a⁻¹ * b ∈ aux_sym_2949 k := by
    intro a b
    show F a = F b ↔ a⁻¹ * b ∈ fixingSubgroup aux_sym_5908 (k : Set ℂ)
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
    obtain ⟨σ, hσ⟩ := ring_hom_alg_hom_eq_lem_29 (R := k) (K := ℂ) (L := ℂ)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl φ.toRingHom
    exact ⟨σ, AlgHom.ext fun y => hσ y⟩
  let e : aux_sym_5908 ⧸ aux_sym_2949 k ≃ (k →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective (Quotient.lift F fun a b h => (hF a b).2 (QuotientGroup.leftRel_apply.1 h))
      ⟨fun x y => Quotient.inductionOn₂ x y fun a b h => QuotientGroup.eq.2 ((hF a b).1 h),
       fun φ => let ⟨σ, h⟩ := hsurj φ; ⟨QuotientGroup.mk σ, h⟩⟩
  rw [Subgroup.index, Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

def ringHomAlgHomComplexDef_19 : aux_sym_5908 →* (ℂ ≃ₐ[ℚ] ℂ) where
  toFun σ := RingEquiv.toRatAlgEquiv σ
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

abbrev intermediateFieldComplexDef (k : AuxStruct297) : AuxStruct297 := IntermediateField.normalClosure ℚ k ℂ

instance h_step_27143 (k : AuxStruct297) [FiniteDimensional ℚ k] : Normal ℚ (intermediateFieldComplexDef k) :=
  (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := k) (L := ℂ)
    fun _ => IsAlgClosed.splits _).normal

def algHomDef_232 (k : AuxStruct297) [FiniteDimensional ℚ k] : aux_sym_5908 →* (intermediateFieldComplexDef k ≃ₐ[ℚ] intermediateFieldComplexDef k) :=
  (AlgEquiv.restrictNormalHom (intermediateFieldComplexDef k)).comp ringHomAlgHomComplexDef_19

theorem complex_eq_lem_690 (k : AuxStruct297) [FiniteDimensional ℚ k] (σ : aux_sym_5908) (x : intermediateFieldComplexDef k) :
    ((algHomDef_232 k σ x : intermediateFieldComplexDef k) : ℂ) = σ x :=
  AlgEquiv.restrictNormalHom_apply (intermediateFieldComplexDef k) (ringHomAlgHomComplexDef_19 σ) x

theorem aux_le_lem_10165 (c₁ e : ℕ) : ∃ C : ℕ, 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have h_step_11716 := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have h_step_504 : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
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

theorem iff_of_subgroup_lem_11 (k : AuxStruct297) [FiniteDimensional ℚ k] (N : Subgroup aux_sym_5908) :
    ∃ L : AuxStruct297, ∀ x, x ∈ L ↔ x ∈ intermediateFieldComplexDef k ∧ ∀ σ ∈ N, σ x = x := by
  refine ⟨(IntermediateField.fixedField (N.map (algHomDef_232 k))).map (intermediateFieldComplexDef k).val, fun x => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 h
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact ⟨y.2, fun σ hσ => (complex_eq_lem_690 k σ y).symm.trans (congrArg Subtype.val (hy _ ⟨σ, hσ, rfl⟩))⟩
  · rintro ⟨hx, hfix⟩
    refine (IntermediateField.mem_map _).2 ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    rintro f ⟨σ, hσ, rfl⟩
    exact Subtype.ext ((complex_eq_lem_690 k σ _).trans (hfix σ hσ))

theorem mem_of_subgroup_lem_12 (k : AuxStruct297) [FiniteDimensional ℚ k] (N : Subgroup aux_sym_5908) (h_step_47642 : aux_sym_2949 k ≤ N) (ρ : aux_sym_5908)
    (hρ : ∀ x ∈ intermediateFieldComplexDef k, (∀ σ ∈ N, σ x = x) → ρ x = x) : ρ ∈ N := by
  have h1 : algHomDef_232 k ρ ∈ IntermediateField.fixingSubgroup
      (IntermediateField.fixedField (N.map (algHomDef_232 k))) := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    apply Subtype.ext
    rw [complex_eq_lem_690]
    exact hρ x x.2 fun σ hσ => (complex_eq_lem_690 k σ x).symm.trans (congrArg Subtype.val (hx _ ⟨σ, hσ, rfl⟩))
  rw [IntermediateField.fixingSubgroup_fixedField] at h1
  obtain ⟨n, hn, h_step_21045⟩ := Subgroup.mem_map.1 h1
  have h2 : n⁻¹ * ρ ∈ N := h_step_47642 ((mem_fixingSubgroup_iff aux_sym_5908).2 fun y hy => by
    have h_step_9341 : y ∈ intermediateFieldComplexDef k := IntermediateField.le_normalClosure k hy
    have e1 := complex_eq_lem_690 k n ⟨y, h_step_9341⟩
    have e2 := complex_eq_lem_690 k ρ ⟨y, h_step_9341⟩
    rw [h_step_21045] at e1
    show n.symm (ρ y) = y
    rw [← e2, e1, n.symm_apply_apply])
  simpa using N.mul_mem hn h2

theorem galois_intermediate_field_of_alg_hom_lem {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (H : Subgroup (E ≃ₐ[F] E)) : IsGalois (IntermediateField.fixedField H) E := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [← Nat.card_congr (IntermediateField.fixingSubgroupEquiv (IntermediateField.fixedField H)).toEquiv,
    IntermediateField.fixingSubgroup_fixedField, IntermediateField.finrank_fixedField_eq_card]

def intermediateFieldAlgHomSubgroupDef {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) :
    E ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers g)] E :=
  AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x => by
    have := x.2
    rw [IntermediateField.mem_fixedField_iff] at this
    exact this g (Subgroup.mem_zpowers g)

theorem eq_of_alg_hom_lem_207 {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) (x : E) :
    intermediateFieldAlgHomSubgroupDef g x = g x := rfl

theorem aux_lem_29450 (h_step_34840 : aux_sym_8136) (h_step_37381 : AuxNs2424.auxDef_6416) (hD : _root_.aux_sym_9078.aux_sym_6091.auxDef_2625) (hR : _root_.aux_sym_9078.aux_sym_6091.auxDef_3853) : auxDef_1838 := by
  classical
  obtain ⟨c₁, hc₁⟩ := h_step_34840
  obtain ⟨c₂, hc₂⟩ := hD
  obtain ⟨C, aux_sym_6041, hCA⟩ := aux_le_lem_10165 c₁ ((c₂ + 2) * c₁)
  refine ⟨C, fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, h_step_47642⟩ := hO
  have aux_sym_11025 : NumberField k := ⟨⟩
  obtain ⟨L, aux_sym_6271⟩ := iff_of_subgroup_lem_11 k N
  have h_step_48183 : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((aux_sym_6271 y).1 hy).2 σ hσ
  have h_step_53199 : L ≤ intermediateFieldComplexDef k := fun y hy => ((aux_sym_6271 y).1 hy).1
  have h_step_34942 : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion h_step_53199).toLinearMap
      fun a b h => (IntermediateField.inclusion h_step_53199).toRingHom.injective h
  have h_step_25519 : NumberField L := ⟨⟩
  have h_step_10567 : N ≤ aux_sym_2949 L := fun σ hσ => (mem_fixingSubgroup_iff aux_sym_5908).2 fun y hy => h_step_48183 σ hσ y hy
  have aux_sym_6804 : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le h_step_47642
    rw [finrank_eq_of_number_field_lem_2 k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le h_step_10567
    rw [finrank_eq_of_number_field_lem_2 L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_6804) this
  have h_step_48531 : ∀ (σ : aux_sym_5908) (x : ℂ), x ∈ intermediateFieldComplexDef k → σ x ∈ intermediateFieldComplexDef k := fun σ x hx =>
    (complex_eq_lem_690 k σ ⟨x, hx⟩) ▸ (algHomDef_232 k σ ⟨x, hx⟩).2
  have h_step_44041 : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨h_step_42628, hfix⟩ := (aux_sym_6271 x).1 hx
    refine (aux_sym_6271 _).2 ⟨h_step_48531 _ _ h_step_42628, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let aux_sym_1453 : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, h_step_44041 x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : aux_sym_5908))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : aux_sym_5908) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : aux_sym_5908))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : aux_sym_5908) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := aux_sym_1453.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have h_step_36334 : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let aux_sym_9700 := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have h_step_32517 : NumberField aux_sym_9700 := ⟨⟩
  have h_step_50758 : IsGalois aux_sym_9700 L := galois_intermediate_field_of_alg_hom_lem _
  let σ : L ≃ₐ[aux_sym_9700] L := intermediateFieldAlgHomSubgroupDef σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨h_step_25804, h_step_6008⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have h_step_2071 : ∀ b, b ∈ h_step_25804 ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [h_step_6008, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ h_step_25804, b := ⟨_, rfl⟩
  have aux_sym_6653 : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ h_step_25804, b := Finset.prod_pos fun b hb => ((h_step_2071 b).1 hb).2.1
  have h_step_23892 : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr aux_sym_6653) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, h_step_34589, aux_sym_7917⟩ := hc₁ aux_sym_9700 L σ r' h_step_23892
  have h_step_44639 : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ h_step_25804, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans h_step_44639)
  obtain ⟨v, h_step_12434, aux_sym_6589, -, -⟩ := h_step_37381 aux_sym_9700 L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm h_step_34589
  have hρ : τ⁻¹ * v.σ ∈ N := mem_of_subgroup_lem_12 k N h_step_47642 _ fun x h_step_42628 hfix => by
    have hxL : x ∈ L := (aux_sym_6271 x).2 ⟨h_step_42628, hfix⟩
    have e' : v.σ x = τ x := (aux_sym_6589 ⟨x, hxL⟩).trans (h_step_36334 ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have h_step_5122 : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨h_step_20519, h_step_45010, -⟩ := hℓ
    refine ⟨h_step_20519, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, aux_sym_8036⟩ := hR L ℓ h_step_20519 (Int.natCast_dvd.2 h_step_45010)
    exact aux_sym_8036 (h_step_48183 σ' (hU ℓ O σ' h_step_20519 hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have h_step_11788 : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg h_step_5122 fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (h_step_11788 ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 h_step_11788)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have h_step_37280 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have h_step_31396 : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have h_step_43442 : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have h_step_35506 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have h_step_46586 : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_step_42921 : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans h_step_43442) hS0 (by positivity)
  have h_step_38942 : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have h_step_30970 : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ h_step_25804, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ h_step_25804, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have aux_sym_6544 : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have aux_sym_1186 : ∀ b ∈ h_step_25804, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((h_step_2071 b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 aux_sym_6544) (Finset.prod_ne_zero_iff.2 aux_sym_1186), Real.log_mul n1 aux_sym_6544,
      Real.log_prod aux_sym_1186]
  have h_step_37358 : ∑ b ∈ h_step_25804, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ h_step_25804, Real.log b ≤ ∑ b ∈ h_step_25804, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((h_step_2071 b).1 hb).2.1) ((h_step_2071 b).1 hb).2.2
      _ = h_step_25804.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_6008 ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) h_step_35506)
  have h_step_14678 : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have h_step_17933 : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have h_step_50473 : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left h_step_46586 (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) h_step_35506) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left h_step_50473 (Nat.cast_nonneg _)
  have h_step_42392 : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [h_step_30970]
    push_cast
    nlinarith
  have h_step_37485 : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := aux_sym_7917
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ h_step_37485 h_step_42392 _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, h_step_12434, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ h_step_25804, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((h_step_2071 p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩

end aux_sym_6671.aux_sym_3065
