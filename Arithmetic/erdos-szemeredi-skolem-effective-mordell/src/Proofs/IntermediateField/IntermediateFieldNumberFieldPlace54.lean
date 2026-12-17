import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs4728

open NumberField Module IntermediateField TensorProduct

theorem of_ring_hom_alg_hom_lem {R S k k' A : Type} [CommRing R] [CommRing S] [Algebra R S] [Field k]
    [Algebra R k] [Field k'] [CommRing A] [Algebra k' A] [Algebra.FormallySmooth k' A]
    (e : k ≃+* k') (β : S →+* A)
    (hc : ∀ r, β (algebraMap R S r) = algebraMap k' A (e (algebraMap R k r)))
    (T : Submonoid R) (hT : ∀ x : k, ∃ a, ∃ s ∈ T, x * algebraMap R k s = algebraMap R k a)
    (aux_sym_8036 : ∀ s ∈ T, algebraMap R k s ≠ 0)
    (hsurj : ∀ y : A, ∃ b, ∃ s ∈ T, y * β (algebraMap R S s) = β b)
    (aux_sym_5181 : ∀ b, β b = 0 → (1 : k) ⊗ₜ[R] b = 0) :
    Algebra.FormallySmooth k (k ⊗[R] S) := by
  let : Algebra k k' := e.toRingHom.toAlgebra
  let : Algebra k A := ((algebraMap k' A).comp e.toRingHom).toAlgebra
  let : Algebra R A := ((algebraMap k A).comp (algebraMap R k)).toAlgebra
  have : IsScalarTower k k' A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R k A := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth k k' :=
    .of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl : k ≃ₐ[k] k')
  have : Algebra.FormallySmooth k A := .comp k k' A
  let h_step_16554 : S →ₐ[R] A := { β with commutes' := fun r => hc r }
  let aux_sym_10258 : k ⊗[R] S →ₐ[k] A :=
    Algebra.TensorProduct.lift (Algebra.ofId k A) h_step_16554 fun _ _ => Commute.all _ _
  have hL : ∀ x b, aux_sym_10258 (x ⊗ₜ b) = algebraMap k A x * β b := fun x b => by
    rw [Algebra.TensorProduct.lift_tmul]; rfl
  have h_step_42946 : ∀ s, β (algebraMap R S s) = algebraMap k A (algebraMap R k s) := fun s => hc s
  have aux_sym_4111 : ∀ z : k ⊗[R] S, ∃ b, ∃ s ∈ T, z = (algebraMap R k s)⁻¹ ⊗ₜ b := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x b =>
      obtain ⟨a, s, hs, h⟩ := hT x
      refine ⟨a • b, s, hs, ?_⟩
      have hx : x = (algebraMap R k s)⁻¹ * algebraMap R k a := by
        rw [← h, mul_comm x, ← mul_assoc, inv_mul_cancel₀ (aux_sym_8036 s hs), one_mul]
      rw [hx, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
    | add x y hx hy =>
      obtain ⟨b, s, hs, rfl⟩ := hx
      obtain ⟨b', s', hs', rfl⟩ := hy
      refine ⟨s' • b + s • b', s * s', T.mul_mem hs hs', ?_⟩
      have h1 : (algebraMap R k s)⁻¹ = algebraMap R k s' * (algebraMap R k (s * s'))⁻¹ := by
        rw [map_mul]; field_simp [aux_sym_8036 s hs, aux_sym_8036 s' hs']
      have h2 : (algebraMap R k s')⁻¹ = algebraMap R k s * (algebraMap R k (s * s'))⁻¹ := by
        rw [map_mul]; field_simp [aux_sym_8036 s hs, aux_sym_8036 s' hs']
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def, Algebra.smul_def,
        ← h1, ← h2]
  have bij : Function.Bijective aux_sym_10258 := by
    refine ⟨(injective_iff_map_eq_zero aux_sym_10258).2 fun z hz => ?_, fun y => ?_⟩
    · obtain ⟨b, s, hs, rfl⟩ := aux_sym_4111 z
      rw [hL] at hz
      have hb : β b = 0 := by
        have h2 := congrArg (algebraMap k A (algebraMap R k s) * ·) hz
        simpa [← mul_assoc, ← map_mul, mul_inv_cancel₀ (aux_sym_8036 s hs)] using h2
      have h1 := aux_sym_5181 b hb
      rw [show (algebraMap R k s)⁻¹ ⊗ₜ[R] b = (algebraMap R k s)⁻¹ • ((1 : k) ⊗ₜ[R] b) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], h1, smul_zero]
    · obtain ⟨b, s, hs, h⟩ := hsurj y
      refine ⟨(algebraMap R k s)⁻¹ ⊗ₜ b, ?_⟩
      rw [hL, ← h, h_step_42946, mul_comm y, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (aux_sym_8036 s hs), map_one,
        one_mul]
  exact .of_equiv (AlgEquiv.ofBijective aux_sym_10258 bij).symm

end AuxNs4728

namespace AuxNs4728

open NumberField Module IntermediateField TensorProduct

theorem aux_lem_13280 {R K : Type} [CommRing R] [Field K] [Algebra R K] (t : K)
    (h : Module.Finite (Algebra.adjoin R {t}) (integralClosure (Algebra.adjoin R {t}) K)) :
    Algebra.FiniteType R (aux_sym_354 R t) := by
  have h1 : Algebra.FiniteType R (Algebra.adjoin R {t}) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  have h2 : Algebra.FiniteType R (integralClosure (Algebra.adjoin R {t}) K) :=
    h1.trans inferInstance
  let e : integralClosure (Algebra.adjoin R {t}) K ≃ₐ[R] aux_sym_354 R t :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  exact h2.equiv e

end AuxNs4728

namespace AuxNs4728

open NumberField Module IntermediateField TensorProduct

theorem aux_sym_172 (hc : Field.AuxNs101) {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]
    (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    SubalgebraStruct2 (aux_sym_354 k t) := by
  obtain ⟨h1, h2, h3, -⟩ := hc k K t ht hfin
  refine ⟨aux_lem_13280 t h1, h2, ?_⟩
  have : FaithfulSMul (aux_sym_354 k t) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine .of_field _ _ fun z => ?_
  obtain ⟨c, hc, hc0, hcz⟩ := h3 z
  refine ⟨⟨c * z, hcz⟩, ⟨c, isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {t}))⟩, ?_⟩
  change z = c * z / c
  rw [mul_div_cancel_left₀ _ hc0]

theorem aux_lem_163 (hc : Field.AuxNs101) (hs : ringHomAlgHomSubalgebraDef_4) {k K : Type} [Field k] [PerfectField k]
    [Field K] [Algebra k K] (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.FormallySmooth k (aux_sym_354 k t) :=
  (hs k K ⟨t, ht, hfin⟩ _ (aux_sym_172 hc t ht hfin)).1.formallySmooth

end AuxNs4728

namespace AuxNs4728

open NumberField Module IntermediateField TensorProduct

section aux_sym_9762
variable {F : Type} [Field F] [NumberField F] {w : FinitePlace F} {O : Subring F}

theorem aux_eq_lem_4394 (h : ∀ a, a ∈ O ↔ w a ≤ 1) : O = (w.maximalIdeal.valuation F).integer := by
  ext a
  rw [h, Valuation.mem_integer_iff, ← w.norm_embedding_eq, FinitePlace.norm_embedding',
    ← NNReal.coe_one, NNReal.coe_le_coe,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem aux_lem_6978 (h : ∀ a, a ∈ O ↔ w a ≤ 1) : IsDiscreteValuationRing O := by
  obtain rfl := aux_eq_lem_4394 h
  infer_instance

theorem aux_lem_125 (h : ∀ a, a ∈ O ↔ w a ≤ 1) : IsFractionRing O F := by
  obtain rfl := aux_eq_lem_4394 h
  infer_instance

theorem aux_sym_2333 {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (I : Ideal R) [I.IsPrime] : I = ⊥ ∨ I = IsLocalRing.maximalIdeal R := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · exact Or.inr (IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance hI))

end aux_sym_9762

section Red
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}
  (D : Field.AuxNs353 F K g)

theorem aux_iff_lem_664 (f : D.V) : D.ρ f = 0 ↔ D.V.valuation f.1 < 1 := by
  rw [← ValuationSubring.valuation_lt_one_iff,
    ← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective D.ρ D.aux_sym_1139), RingHom.mem_ker]

theorem aux_sym_5914 (a : F) : algebraMap F K a ∈ D.V ↔ a ∈ D.O := (D.mem a).2.trans (D.mem a).1.symm

theorem alg_hom_mem_lem_28 (f : D.V) (hf : f.1 ∈ (algebraMap F K).range) :
    D.ρ f ∈ (algebraMap D.κ D.L).range := by
  have h : D.ρ f ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨f, hf, rfl⟩
  rwa [D.constants] at h

theorem aux_lem_9818 : ∃ τ : D.O →+* D.κ, Function.Surjective τ ∧
    ∀ (a : D.O) (f : D.V), f.1 = algebraMap F K a → D.ρ f = algebraMap D.κ D.L (τ a) := by
  let c : D.O →+* D.V :=
    ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (aux_sym_5914 D a).2 a.2
  have inj := (algebraMap D.κ D.L).injective
  choose t ht using fun a : D.O => alg_hom_mem_lem_28 D (c a) ⟨a, rfl⟩
  refine ⟨⟨⟨⟨t, inj ?_⟩, fun a b => inj ?_⟩, inj ?_, fun a b => inj ?_⟩, fun x => ?_,
    fun a f hf => ?_⟩
  · simp only [ht, map_one]
  · simp only [ht, map_mul]
  · simp only [ht, map_zero]
  · simp only [ht, map_add]
  · obtain ⟨f, ⟨a, ha⟩, hf⟩ : algebraMap D.κ D.L x ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [D.constants]; exact ⟨x, rfl⟩
    refine ⟨⟨a, (aux_sym_5914 D a).1 (ha ▸ f.2)⟩, inj ((ht _).trans ?_)⟩
    rw [← hf]
    exact congrArg D.ρ (Subtype.ext ha)
  · exact (congrArg D.ρ (Subtype.ext hf)).trans (ht a).symm

theorem aux_ne_zero_lem_190 : D.ρ D.φ ≠ 0 := fun h => D.regular.1 (h ▸ zero_mem _)

theorem aux_eq_lem_13284 : D.V.valuation D.φ.1 = 1 :=
  (D.V.valuation_le_one D.φ).antisymm
    (not_lt.1 fun h => aux_ne_zero_lem_190 D ((aux_iff_lem_664 D _).2 h))

theorem aux_lem_19810 : Transcendental F D.φ.1 ∧ FiniteDimensional F⟮D.φ.1⟯ K :=
  (D.aux_sym_2928.1.2 _ fun h => D.regular.1 (alg_hom_mem_lem_28 D _ h)).imp_right And.left

theorem aux_lem_5547 :
    Transcendental D.κ (D.ρ D.φ) ∧ FiniteDimensional D.κ⟮D.ρ D.φ⟯ D.L :=
  (D.aux_sym_2928.2.2 _ D.regular.1).imp_right And.left

theorem aux_mem_lem_2063 {f : K} (hf : f ∈ Algebra.adjoin D.O {D.φ.1}) : f ∈ D.V := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ D.φ.2
  | algebraMap a => exact (aux_sym_5914 D a).2 a.2
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem aux_mem_lem_2456 (f : D.V) (hf : f.1 ∈ Algebra.adjoin D.O {D.φ.1}) :
    D.ρ f ∈ Algebra.adjoin D.κ {D.ρ D.φ} := by
  obtain ⟨f, hV⟩ := f
  change f ∈ _ at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (congrArg D.ρ (Subtype.ext hx))
  | algebraMap a =>
    obtain ⟨b, hb⟩ := alg_hom_mem_lem_28 D ⟨_, hV⟩ ⟨a, rfl⟩
    exact hb ▸ Subalgebra.algebraMap_mem _ b
  | add x y hx' hy' hx hy =>
    exact (map_add D.ρ ⟨x, aux_mem_lem_2063 D hx'⟩ ⟨y, aux_mem_lem_2063 D hy'⟩).symm ▸
      add_mem (hx _) (hy _)
  | mul x y hx' hy' hx hy =>
    exact (map_mul D.ρ ⟨x, aux_mem_lem_2063 D hx'⟩ ⟨y, aux_mem_lem_2063 D hy'⟩).symm ▸
      mul_mem (hx _) (hy _)

def ringHomDef_89 : Algebra.adjoin D.O {D.φ.1} →+* D.V :=
  (Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict D.V fun f => aux_mem_lem_2063 D f.2

theorem aux_sym_10156 {f : K} (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f) : f ∈ D.V := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (hf.map_of_comp_eq (ringHomDef_89 D) (RingHom.id K) (RingHom.ext fun _ => rfl) : IsIntegral D.V f)
  exact (show y.1 = f from hy) ▸ y.2

theorem aux_lem_18928 (f : D.V) (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1) :
    IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) (D.ρ f) := by
  let := (ringHomDef_89 D).toAlgebra
  have : IsScalarTower (Algebra.adjoin D.O {D.φ.1}) D.V K := .of_algebraMap_eq fun _ => rfl
  have h : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f :=
    (isIntegral_algebraMap_iff (B := K)).1 hf
  exact h.map_of_comp_eq ((D.ρ.comp (ringHomDef_89 D)).codRestrict (Algebra.adjoin D.κ {D.ρ D.φ})
    fun x => aux_mem_lem_2456 D _ x.2) D.ρ (RingHom.ext fun _ => rfl)

def aux_decl_130 : D.V :=
  ⟨D.φ.1⁻¹, (D.V.valuation_le_one_iff _).1 (by rw [map_inv₀, aux_eq_lem_13284, inv_one])⟩

theorem aux_lem_12347 : D.ρ (aux_decl_130 D) = (D.ρ D.φ)⁻¹ := by
  have h : D.φ.1 ≠ 0 := fun h => by simpa [h] using aux_eq_lem_13284 D
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← map_one D.ρ]
  exact congrArg D.ρ (Subtype.ext (inv_mul_cancel₀ h))

theorem aux_eq_lem_1203 {k E : Type} [Field k] [Field E] [Algebra k E] (x : E) : k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k x⁻¹)))

def swap : Field.AuxNs353 F K g := { D with
  φ := aux_decl_130 D
  regular := by
    rw [aux_lem_12347, aux_eq_lem_1203, show (aux_decl_130 D).1 = D.φ.1⁻¹ from rfl, aux_eq_lem_1203]
    exact ⟨fun ⟨a, ha⟩ => D.regular.1 ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩, D.regular.2⟩ }

end Red

end AuxNs4728

namespace AuxNs4728

open NumberField Module IntermediateField TensorProduct

section Main
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem ring_hom_eq_of_subalgebra_lem_2 {R k L : Type} [CommRing R] [CommRing k] [CommRing L] [Algebra R L] [Algebra k L]
    (S : Subalgebra R L) (A : Subalgebra k L) (h : ∀ x ∈ S, x ∈ A) : ∃ β : S →+* A, ∀ x, (β x : L) = x :=
  ⟨S.val.toRingHom.codRestrict A fun x => h x.1 x.2, fun _ => rfl⟩

theorem aux_lem_24141 {R S k A : Type} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Field k] [Algebra R k]
    [IsFractionRing R k] [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A] (β : S →+* A)
    (hc : ∀ r, β (algebraMap R S r) = algebraMap k A (algebraMap R k r))
    (hs : ∀ y, ∃ b, ∃ s ∈ nonZeroDivisors R, y * β (algebraMap R S s) = β b) (hz : ∀ b, β b = 0 → b = 0) :
    Algebra.FormallySmooth (⊥ : Ideal R).ResidueField ((⊥ : Ideal R).Fiber S) := by
  refine of_ring_hom_alg_hom_lem (IsLocalization.algEquiv (nonZeroDivisors R) (⊥ : Ideal R).ResidueField k).toRingEquiv β
    (fun r => (hc r).trans (congrArg _ (AlgEquiv.commutes _ r).symm)) (nonZeroDivisors R) (fun x => ?_)
    (fun s hs => ?_) hs (fun b hb => ?_)
  · obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) x
    exact ⟨a, s, s.2, h⟩
  · exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  · rw [hz b hb, TensorProduct.tmul_zero]

theorem alg_hom_eq_of_ring_hom_lem_4 (E : AuxStruct306) (D : Field.AuxNs353 F K g)
    (β : aux_sym_354 D.O D.φ.1 →+* aux_sym_354 F D.φ.1) (h : ∀ x, (β x : K) = x)
    (y : aux_sym_354 F D.φ.1) : ∃ b, ∃ s ∈ nonZeroDivisors D.O,
      y * β (algebraMap D.O _ s) = β b := by
  obtain ⟨-, -, aux_sym_1515, aux_sym_446⟩ := E.regular F K g D
  obtain ⟨-, aux_sym_446⟩ := aux_sym_446 D.φ.1 (Set.mem_insert _ _)
  obtain ⟨a, ha⟩ := aux_sym_1515 y.1
  by_cases hy : y.1 ∈ D.V
  · refine ⟨⟨y.1, (aux_sym_446 y.1).2 ⟨hy, y.2⟩⟩, 1, one_mem _, Subtype.ext ?_⟩
    rw [map_one, map_one, mul_one, h]
  · have hy' : 1 < D.V.valuation y.1 := not_le.1 fun h => hy ((D.V.valuation_le_one_iff _).1 h)
    have ha0 : a ≠ 0 := fun h => by simp [h] at ha; simp [ha] at hy'
    have hinv : algebraMap F K a⁻¹ ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, map_inv₀, map_inv₀, ← ha]
      exact (inv_lt_one_of_one_lt₀ hy').le
    have hs : a⁻¹ ∈ D.O := (aux_sym_5914 D _).1 hinv
    have hb : algebraMap F K a⁻¹ * y.1 ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, map_mul, ha, ← map_mul D.V.valuation,
        ← map_mul (algebraMap F K), inv_mul_cancel₀ ha0, map_one, map_one]
    refine ⟨⟨_, (aux_sym_446 _).2 ⟨hb, (aux_sym_354 F D.φ.1).mul_mem (Subalgebra.algebraMap_mem _ a⁻¹) y.2⟩⟩,
      ⟨a⁻¹, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h' => ?_, Subtype.ext ?_⟩
    · exact inv_ne_zero ha0 ((Subtype.ext_iff.1 h').trans (ZeroMemClass.coe_zero _))
    · rw [MulMemClass.coe_mul, h, h, Subalgebra.coe_algebraMap,
        IsScalarTower.algebraMap_apply D.O F K, mul_comm]
      rfl

theorem eq_zero_of_ring_hom_lem_5 (D : Field.AuxNs353 F K g)
    (β : aux_sym_354 D.O D.φ.1 →+* aux_sym_354 F D.φ.1) (h : ∀ x, (β x : K) = x)
    (b : aux_sym_354 D.O D.φ.1) (hb : β b = 0) : b = 0 := by
  apply Subtype.ext
  rw [← h, hb, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]

theorem aux_sym_7162 (E : AuxStruct306) (hs : ringHomAlgHomSubalgebraDef_4) (D : Field.AuxNs353 F K g) [IsFractionRing D.O F] :
    Algebra.FormallySmooth (⊥ : Ideal D.O).ResidueField
      ((⊥ : Ideal D.O).Fiber (aux_sym_354 D.O D.φ.1)) := by
  obtain ⟨β, h⟩ := ring_hom_eq_of_subalgebra_lem_2 (aux_sym_354 D.O D.φ.1) (aux_sym_354 F D.φ.1)
    fun f hf => (((E.regular F K g D).2.2.2 D.φ.1 (Set.mem_insert _ _)).2 f |>.1 hf).2
  obtain ⟨aux_sym_6778, hfin⟩ := aux_lem_19810 D
  have := aux_lem_163 E.closure hs D.φ.1 aux_sym_6778 hfin
  refine aux_lem_24141 (k := F) β (fun r => Subtype.ext ?_) (alg_hom_eq_of_ring_hom_lem_4 E D β h) (eq_zero_of_ring_hom_lem_5 D β h)
  rw [h, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]

theorem aux_sym_2069 (E : AuxStruct306) (hs : ringHomAlgHomSubalgebraDef_4) (D : Field.AuxNs353 F K g)
    [IsLocalRing D.O] :
    Algebra.FormallySmooth (IsLocalRing.maximalIdeal D.O).ResidueField
      ((IsLocalRing.maximalIdeal D.O).Fiber (aux_sym_354 D.O D.φ.1)) := by
  obtain ⟨hκ, -, aux_sym_1515, aux_sym_446⟩ := E.regular F K g D
  obtain ⟨-, aux_sym_446⟩ := aux_sym_446 D.φ.1 (Set.mem_insert _ _)
  have h_step_1037 := E.aux_sym_1139 F K g D
  obtain ⟨aux_sym_6778, hfin⟩ := aux_lem_5547 D
  have := aux_lem_163 E.closure hs (D.ρ D.φ) aux_sym_6778 hfin
  obtain ⟨τ, hτ, h_step_31378⟩ := aux_lem_9818 D
  let m := IsLocalRing.maximalIdeal D.O
  let k := m.ResidueField
  have aux_sym_5181 : m ≤ RingHom.ker τ := (IsLocalRing.ker_eq_maximalIdeal τ hτ).ge
  have hunit : m.primeCompl ≤ (IsUnit.submonoid D.κ).comap τ := fun x hx => by
    have hu : IsUnit x := by
      by_contra h
      exact hx ((IsLocalRing.mem_maximalIdeal x).2 h)
    exact (IsUnit.mem_submonoid_iff _).2 (hu.map τ)
  let ℓ := Ideal.ResidueField.lift m τ aux_sym_5181 hunit
  have hℓ : ∀ r, ℓ (algebraMap D.O k r) = τ r := Ideal.ResidueField.lift_algebraMap _ _ _ hunit
  let e : k ≃+* D.κ := RingEquiv.ofBijective ℓ ⟨ℓ.injective, fun y => by
    obtain ⟨r, hr⟩ := hτ y
    exact ⟨algebraMap D.O k r, (hℓ r).trans hr⟩⟩
  let ι : aux_sym_354 D.O D.φ.1 →+* D.V :=
    (aux_sym_354 D.O D.φ.1).val.toRingHom.codRestrict D.V fun x => aux_sym_10156 D x.2
  let β : aux_sym_354 D.O D.φ.1 →+* aux_sym_354 D.κ (D.ρ D.φ) :=
    (D.ρ.comp ι).codRestrict (aux_sym_354 D.κ (D.ρ D.φ)) fun x => aux_lem_18928 D (ι x) x.2
  refine of_ring_hom_alg_hom_lem e β (fun r => Subtype.ext ?_) ⊥ (fun x => ?_) (fun s hs => ?_) (fun y => ?_)
    (fun b hb => ?_)
  · show D.ρ (ι (algebraMap D.O _ r)) =
      ((algebraMap D.κ (aux_sym_354 D.κ (D.ρ D.φ)) (ℓ (algebraMap D.O k r)) :
        aux_sym_354 D.κ (D.ρ D.φ)) : D.L)
    rw [Subalgebra.coe_algebraMap, hℓ]
    refine h_step_31378 r _ ?_
    show ((algebraMap D.O (aux_sym_354 D.O D.φ.1) r : aux_sym_354 D.O D.φ.1) : K) = _
    rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply D.O F K]
    rfl
  · obtain ⟨a, ha⟩ := Ideal.algebraMap_residueField_surjective m x
    exact ⟨a, 1, one_mem _, by rw [map_one, mul_one, ha]⟩
  · rw [Submonoid.mem_bot.1 hs, map_one]
    exact one_ne_zero
  · obtain ⟨f, hf, hfy⟩ := (h_step_1037 y.1).1 y.2
    refine ⟨⟨f.1, hf⟩, 1, one_mem _, ?_⟩
    rw [map_one, map_one, mul_one]
    exact Subtype.ext hfy.symm
  · have aux_sym_989 : D.ρ (ι b) = 0 := by
      have := congrArg Subtype.val hb
      rwa [ZeroMemClass.coe_zero] at this
    have aux_sym_6589 : D.V.valuation b.1 < 1 := (aux_iff_lem_664 D _).1 aux_sym_989
    by_cases hz : b.1 = 0
    · rw [show b = 0 from Subtype.ext hz, TensorProduct.tmul_zero]
    obtain ⟨a, ha⟩ := aux_sym_1515 b.1
    have hvb : D.V.valuation b.1 ≠ 0 := by simpa using hz
    have ha0 : a ≠ 0 := fun h => hvb (by rw [ha, h, map_zero, map_zero])
    have h_step_34449 : algebraMap F K a ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, ← ha]; exact aux_sym_6589.le
    let a' : D.O := ⟨a, (aux_sym_5914 D a).1 h_step_34449⟩
    have ham : a' ∈ m := by
      change a' ∈ IsLocalRing.maximalIdeal D.O
      rw [← IsLocalRing.ker_eq_maximalIdeal τ hτ, RingHom.mem_ker]
      have h1 := h_step_31378 a' ⟨_, h_step_34449⟩ rfl
      rw [(aux_iff_lem_664 D _).2 (by rw [← ha]; exact aux_sym_6589)] at h1
      exact (algebraMap D.κ D.L).injective (h1.symm.trans (map_zero _).symm)
    have hV' : algebraMap F K a⁻¹ * b.1 ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, map_mul, ha, ← map_mul D.V.valuation,
        ← map_mul (algebraMap F K), inv_mul_cancel₀ ha0, map_one, map_one]
    let b' : aux_sym_354 D.O D.φ.1 := ⟨_, (aux_sym_446 _).2 ⟨hV', (aux_sym_354 F D.φ.1).mul_mem
      (Subalgebra.algebraMap_mem _ a⁻¹) ((aux_sym_446 b.1).1 b.2).2⟩⟩
    have h_step_51704 : b = a' • b' := Subtype.ext (by
      rw [SetLike.val_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply D.O F K]
      show b.1 = algebraMap F K a * (algebraMap F K a⁻¹ * b.1)
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul])
    rw [h_step_51704, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      (Ideal.algebraMap_residueField_eq_zero).2 ham, TensorProduct.zero_tmul]

theorem aux_lem_2868 (E : AuxStruct306) (hs : ringHomAlgHomSubalgebraDef_4) (D : Field.AuxNs353 F K g) :
    Algebra.Smooth D.O (aux_sym_354 D.O D.φ.1) ∧
      Module.Finite (Algebra.adjoin D.O {D.φ.1})
        (integralClosure (Algebra.adjoin D.O {D.φ.1}) K) := by
  have hmem : ∀ a, a ∈ D.O ↔ D.w a ≤ 1 := fun a => (D.mem a).1
  have := aux_lem_6978 hmem
  have := aux_lem_125 hmem
  obtain ⟨-, -, -, aux_sym_446⟩ := E.regular F K g D
  obtain ⟨aux_sym_3024, -⟩ := aux_sym_446 D.φ.1 (Set.mem_insert _ _)
  refine ⟨?_, aux_sym_3024⟩
  have : Algebra.FinitePresentation D.O (aux_sym_354 D.O D.φ.1) :=
    Algebra.FinitePresentation.of_finiteType.1 (aux_lem_13280 _ aux_sym_3024)
  have : Module.Flat D.O (aux_sym_354 D.O D.φ.1) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro b ⟨⟨r, hr⟩, h⟩
    have h2 : (r • b : aux_sym_354 D.O D.φ.1) = 0 := h
    have h' : algebraMap D.O K r * b.1 = 0 := by
      have := congrArg Subtype.val h2
      rwa [SetLike.val_smul, ZeroMemClass.coe_zero, Algebra.smul_def] at this
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact absurd (Subtype.ext ((algebraMap F K).injective (h0.trans (map_zero _).symm)))
        (nonZeroDivisors.ne_zero hr)
    · exact (Submodule.mem_bot _).2 (Subtype.ext h0)
  refine Algebra.Smooth.of_formallySmooth_fiber fun I _ => ?_
  rcases aux_sym_2333 I with rfl | rfl
  · exact aux_sym_7162 E hs D
  · exact aux_sym_2069 E hs D

end Main

end AuxNs4728


theorem aux_lem_9754 : auxDef_1728 := by
  intro E _ _ hs F K _ _ _ _ w O g hO hF h_step_23599
  obtain ⟨V, κ, L, _, _, _, ρ, φ, hV, hρ, hconst, hgen, hφ, aux_sym_8921⟩ := h_step_23599
  let D : Field.AuxNs353 F K g :=
    { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := φ
      mem := fun a => ⟨hO a, hV a⟩, aux_sym_1139 := hρ, constants := hconst, aux_sym_2928 := ⟨hF, hgen⟩
      regular := ⟨hφ, aux_sym_8921⟩ }
  refine ⟨φ.1, (AuxNs4728.aux_lem_19810 D).1, ?_⟩
  rintro ψ (rfl | rfl)
  · exact AuxNs4728.aux_lem_2868 E hs D
  · exact AuxNs4728.aux_lem_2868 E hs (AuxNs4728.swap D)

end aux_sym_5167.AuxNs2369
