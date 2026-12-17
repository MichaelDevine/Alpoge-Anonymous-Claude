import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs4826

open CategoryTheory AlgebraicGeometry

theorem scheme_eq_lem_98 {R : Type} [CommRing R] (X : Scheme.{0}) [IsIntegral X]
    (t : X ⟶ Spec (.of R)) :
    X.fromSpecStalk (genericPoint X) ≫ t = Spec.map (CommRingCat.ofHom (aux_sym_391 t)) := by
  have h1 : t = X.toSpecΓ ≫ Spec.map t.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  conv_lhs => rw [h1, Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem of_scheme_lem_229 (X : Scheme.{0}) [IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨?_⟩
  refine Dense.mono ?_ (show Dense ({genericPoint X} : Set X) from ?_)
  · rintro _ rfl
    exact ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint⟩
  · rw [dense_iff_closure_eq]
    exact genericPoint_closure X

theorem aux_sym_1139 {S : CommRingCat.{0}} [IsLocalRing S] {K : Type} [Field K] (r : S ⟶ CommRingCat.of K)
    [IsLocalHom r.hom] (A : Set K) (hA : A ⊆ Set.range r.hom)
    (hK : ∀ k : K, ∃ a ∈ A, ∃ s ∈ A, s ≠ 0 ∧ k = a / s) : Function.Surjective r.hom := by
  intro k
  obtain ⟨a, ha, s, hs, hs0, rfl⟩ := hK k
  obtain ⟨x, rfl⟩ := hA ha
  obtain ⟨y, rfl⟩ := hA hs
  have hu : IsUnit y := (isUnit_map_iff r.hom y).mp (Ne.isUnit hs0)
  refine ⟨x * hu.unit⁻¹.1, ?_⟩
  rw [map_mul, div_eq_mul_inv]
  congr 1
  rw [map_units_inv, IsUnit.unit_spec]


theorem scheme_surjective_of_subalgebra_lem {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K)
    (hK : ∀ k : K, ∃ a ∈ A, ∃ s ∈ A, s ≠ 0 ∧ k = a / s) {Y : Scheme.{0}}
    (a : Spec (.of A) ⟶ Y) [IsOpenImmersion a] :
    Function.Surjective (Scheme.stalkClosedPointTo (spec A.val.toRingHom ≫ a)).hom := by
  rw [Scheme.stalkClosedPointTo_comp]
  have hq : Function.Surjective (Scheme.stalkClosedPointTo (spec A.val.toRingHom)).hom := by
    refine aux_sym_1139 _ (Set.range A.val) ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨(Spec (.of A)).presheaf.germ ⊤ _ trivial ((Scheme.ΓSpecIso (.of A)).inv x), ?_⟩
      have := congrArg (fun g => g.hom ((Scheme.ΓSpecIso (.of A)).inv x))
        (Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom A.val.toRingHom))
      simp at this
      exact this
    · intro k
      obtain ⟨a, ha, s, hs, h0, e⟩ := hK k
      exact ⟨a, ⟨⟨a, ha⟩, rfl⟩, s, ⟨⟨s, hs⟩, rfl⟩, h0, e⟩
  intro y
  obtain ⟨z, rfl⟩ := hq y
  obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (a.stalkMap ((spec A.val.toRingHom) (IsLocalRing.closedPoint K)))).2 z
  exact ⟨w, rfl⟩

theorem local_ring_eq_of_scheme_ring_hom_lem {X Y : Scheme.{0}} [IsIntegral X] {A K : Type} [CommRing A] [Field K]
    (f : A →+* K) (hf : Function.Injective f) (a : Spec (.of A) ⟶ Y) [IsOpenImmersion a]
    (h : X ⟶ Y) (hinj : Function.Injective h.base) (ψ : Spec (.of K) ⟶ X)
    (hψ : ψ ≫ h = spec f ≫ a) : ψ (IsLocalRing.closedPoint K) = genericPoint X := by
  set p0 := (spec f) (IsLocalRing.closedPoint K) with h_step_6152
  have hx : h (ψ (IsLocalRing.closedPoint K)) = a p0 := by
    have := congrArg (fun g => g (IsLocalRing.closedPoint K)) hψ
    exact this
  have hp0 : p0.asIdeal = ⊥ := by
    ext y
    change f y ∈ IsLocalRing.maximalIdeal K ↔ y ∈ (⊥ : Ideal A)
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not,
      Ideal.mem_bot]
    exact ⟨fun e => hf (by simpa using e), fun e => by simp [e]⟩
  have hg' : h (genericPoint X) ⤳ h (ψ (IsLocalRing.closedPoint K)) :=
    (genericPoint_specializes _).map h.continuous
  rw [hx] at hg'
  obtain ⟨p, hp⟩ : h (genericPoint X) ∈ Set.range a :=
    hg'.mem_open a.isOpenEmbedding.isOpen_range ⟨p0, rfl⟩
  rw [← hp] at hg'
  have hpp : p ⤳ p0 := a.isOpenEmbedding.isInducing.specializes_iff.mp hg'
  have hle : p.asIdeal ≤ p0.asIdeal := (PrimeSpectrum.le_iff_specializes (R := A) p p0).mpr hpp
  have hpe : p = p0 := PrimeSpectrum.ext (le_antisymm hle (by rw [hp0]; exact bot_le))
  apply hinj
  rw [hx, ← hp, hpe]

theorem of_scheme_lem_324 {F : Type} [Field F] (O : ValuationSubring F) {X Y : Scheme.{0}}
    {i : X ⟶ Y} {t' : X ⟶ Spec (.of F)} {t : Y ⟶ Spec (.of O)}
    (hpb : IsPullback i t' t (spec O.subtype)) : IsPreimmersion i := by
  have h1 : IsPreimmersion (spec O.subtype) :=
    IsPreimmersion.of_isLocalization (R := O) (S := F) (nonZeroDivisors O)
  exact MorphismProperty.of_isPullback (P := @IsPreimmersion) hpb.flip h1

theorem scheme_eq_lem_92 {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (x : X)
    (hx : x = genericPoint X) (r : X.presheaf.stalk x ⟶ CommRingCat.of L) (ψ : Spec (.of L) ⟶ X)
    (h : Spec.map r ≫ X.fromSpecStalk x = ψ) (hs : Function.Surjective r.hom) :
    ∃ r' : X.presheaf.stalk (genericPoint X) ⟶ CommRingCat.of L,
      Spec.map r' ≫ X.fromSpecStalk _ = ψ ∧ Function.Surjective r'.hom := by
  subst hx
  exact ⟨r, h, hs⟩

section
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (φ : K)


theorem aux_ne_zero_lem_1018 (y : K) (hy : y ∈ Algebra.adjoin F {φ}) :
    ∃ c : O, c ≠ 0 ∧ (c : F) • y ∈ Algebra.adjoin O {φ} := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    refine ⟨1, one_ne_zero, ?_⟩
    simp only [OneMemClass.coe_one, one_smul, hx]
    exact Algebra.subset_adjoin rfl
  | algebraMap r =>
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := O) r
    refine ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
    have hc0 : (c : F) ≠ 0 := by
      have := nonZeroDivisors.ne_zero hc
      exact_mod_cast this
    rw [Algebra.smul_def, ← map_mul]
    have : (c : F) * (algebraMap O F b / algebraMap O F c) = (b : F) := by
      change (c : F) * ((b : F) / (c : F)) = (b : F)
      field_simp
    rw [this]
    exact Subalgebra.algebraMap_mem _ b
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have e : ((c * d : O) : F) • (x + y) = (d : F) • ((c : F) • x) + (c : F) • ((d : F) • y) := by
      rw [MulMemClass.coe_mul, smul_add, smul_smul, smul_smul, mul_comm (d : F) (c : F)]
    rw [e]
    exact add_mem (Subalgebra.smul_mem _ hcx d) (Subalgebra.smul_mem _ hdy c)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have e : ((c * d : O) : F) • (x * y) = ((c : F) • x) * ((d : F) • y) := by
      rw [smul_mul_smul_comm]
      simp
    rw [e]
    exact mul_mem hcx hdy

theorem aux_lem_3985 (x : K) (hx : x ∈ Algebra.adjoin O {φ}) : x ∈ Algebra.adjoin F {φ} := by
  have h : Algebra.adjoin O {φ} ≤ (Algebra.adjoin F {φ}).restrictScalars O :=
    Algebra.adjoin_le (fun y hy => Algebra.subset_adjoin (R := F) hy)
  exact h hx

theorem aux_lem_17167 {a : K} (ha : a ∈ aux_sym_354 F φ) : IsIntegral (Algebra.adjoin F {φ}) a := by
  rw [aux_sym_354, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at ha
  exact ha

theorem aux_sym_321 {a : K} (ha : IsIntegral (Algebra.adjoin O {φ}) a) : a ∈ aux_sym_354 O φ := by
  rw [aux_sym_354, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact ha

theorem aux_sym_4310 {a : K} (hint : IsIntegral (Algebra.adjoin F {φ}) a) :
    IsAlgebraic (Algebra.adjoin O {φ}) a := by
  let _ : Algebra (Algebra.adjoin O {φ}) (Algebra.adjoin F {φ}) :=
    (RingHom.codRestrict (Algebra.adjoin O {φ}).val.toRingHom (Algebra.adjoin F {φ})
      (fun x => aux_lem_3985 O φ x.1 x.2)).toAlgebra
  have _ : IsScalarTower (Algebra.adjoin O {φ}) (Algebra.adjoin F {φ}) K :=
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have _ : Algebra.IsAlgebraic (Algebra.adjoin O {φ}) (Algebra.adjoin F {φ}) := ⟨fun s => by
    obtain ⟨c, hc, hcs⟩ := aux_ne_zero_lem_1018 O φ s.1 s.2
    refine IsAlgebraic.of_smul_isIntegral (y := algebraMap O (Algebra.adjoin O {φ}) c) ?_ ?_
    · rw [isNilpotent_iff_eq_zero]
      intro h
      apply hc
      have h1 := congrArg (algebraMap (Algebra.adjoin O {φ}) K) h
      rw [map_zero, ← IsScalarTower.algebraMap_apply O (Algebra.adjoin O {φ}) K,
        IsScalarTower.algebraMap_apply O F K] at h1
      have h2 := (map_eq_zero_iff _ (algebraMap F K).injective).mp h1
      exact (map_eq_zero_iff _ (IsFractionRing.injective O F)).mp h2
    · rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin O {φ})
        (Algebra.adjoin F {φ}) K) Subtype.val_injective]
      have e : IsScalarTower.toAlgHom (Algebra.adjoin O {φ}) (Algebra.adjoin F {φ}) K
          (algebraMap O (Algebra.adjoin O {φ}) c • s) =
          algebraMap (Algebra.adjoin O {φ}) K ⟨(c : F) • s.1, hcs⟩ := by
        rw [IsScalarTower.coe_toAlgHom', Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
          IsScalarTower.algebraMap_apply O F K, ← Algebra.smul_def]
        rfl
      rw [e]
      exact isIntegral_algebraMap⟩
  exact hint.isAlgebraic.restrictScalars (Algebra.adjoin O {φ})

theorem aux_ne_zero_lem_823 (a : K) (ha : a ∈ aux_sym_354 F φ) :
    ∃ y ∈ aux_sym_354 O φ, y ≠ 0 ∧ y * a ∈ aux_sym_354 O φ := by
  obtain ⟨y, hy0, h_step_6147⟩ := (aux_sym_4310 O φ (aux_lem_17167 φ ha)).exists_integral_multiple
  refine ⟨y.1, aux_sym_321 O φ (isIntegral_algebraMap (x := y)), fun h => hy0 (Subtype.ext h),
    aux_sym_321 O φ ?_⟩
  rw [Algebra.smul_def] at h_step_6147
  exact h_step_6147

theorem aux_sym_8086 [PerfectField F] (B : AuxStruct230) (h_step_18509 : auxDef_145 F K) (hφ : Transcendental F φ) :
    ∀ k : K, ∃ a ∈ aux_sym_354 O φ, ∃ s ∈ aux_sym_354 O φ, s ≠ 0 ∧ k = a / s := by
  have hfr : IsFractionRing (aux_sym_354 F φ) K := (B.aux_sym_2939 F K h_step_18509 φ hφ).1.1.fraction
  intro k
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := aux_sym_354 F φ) k
  obtain ⟨aux_sym_7712, hya, h_step_52867, h_step_46682⟩ := aux_ne_zero_lem_823 O φ a.1 a.2
  obtain ⟨aux_sym_7479, aux_sym_3988, h_step_15510, h_step_16049⟩ := aux_ne_zero_lem_823 O φ s.1 s.2
  have hs0 : algebraMap (aux_sym_354 F φ) K s ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  have h_step_52723 : (s : K) ≠ 0 := hs0
  refine ⟨(aux_sym_7712 * a) * aux_sym_7479, mul_mem h_step_46682 aux_sym_3988, (aux_sym_7479 * s) * aux_sym_7712, mul_mem h_step_16049 hya,
    mul_ne_zero (mul_ne_zero h_step_15510 h_step_52723) h_step_52867, ?_⟩
  change (a : K) / (s : K) = _
  field_simp

end


theorem aux_sym_8590 : auxDef_14055 := by
  intro B F _ _ C O φ G hφ
  have h0 : φ ≠ 0 := fun h => hφ (h ▸ isAlgebraic_zero)
  obtain ⟨G', i', hpb⟩ := B.aux_sym_10989 F C.field O φ G h0
  have hff := (B.words' F C).1
  obtain ⟨C', e, he, -, -⟩ := B.aux_sym_6512 F C.field φ G' hff hφ
  have _ := G.scheme_fld_17
  have h_step_1804 : (spec (aux_sym_354 O φ).val.toRingHom ≫ G.a) ≫ G.t =
      spec (algebraMap F C.field) ≫ spec O.subtype := by
    rw [Category.assoc, G.aux_sym_4442]
    simp only [spec, ← Spec.map_comp]
    rfl
  set ψ := spec (aux_sym_354 O φ).val.toRingHom ≫ G.a with h_step_40154
  let ψ' := hpb.lift ψ (spec (algebraMap F C.field)) h_step_1804
  have h_step_21854 : ψ' ≫ i' = ψ := hpb.lift_fst _ _ _
  have h_step_19979 : ψ' ≫ G'.t = spec (algebraMap F C.field) := hpb.lift_snd _ _ _
  let ψ'' := ψ' ≫ e.inv
  have h_step_6078 : ψ'' ≫ C'.hom = spec (algebraMap F C.field) := by
    rw [← he, Category.assoc, e.inv_hom_id_assoc, h_step_19979]
  have h_step_40808 : ψ'' ≫ (e.hom ≫ i') = ψ := by
    rw [Category.assoc, e.inv_hom_id_assoc, h_step_21854]
  have _ := of_scheme_lem_324 O hpb
  have hinj : Function.Injective (e.hom ≫ i').base := (e.hom ≫ i').isEmbedding.injective
  have hgen := local_ring_eq_of_scheme_ring_hom_lem (aux_sym_354 O φ).val.toRingHom Subtype.val_injective G.a (e.hom ≫ i')
    hinj ψ'' h_step_40808
  have hsurj : Function.Surjective (Scheme.stalkClosedPointTo ψ'').hom := by
    have h1 := scheme_surjective_of_subalgebra_lem (aux_sym_354 O φ) (aux_sym_8086 O φ B hff.1 hφ) G.a
    rw [← h_step_40154, ← h_step_40808, Scheme.stalkClosedPointTo_comp] at h1
    intro y
    obtain ⟨w, hw⟩ := h1 y
    exact ⟨_, hw⟩
  obtain ⟨r, hr, hrs⟩ := scheme_eq_lem_92 _ hgen (Scheme.stalkClosedPointTo ψ'') ψ''
    (Scheme.Spec_stalkClosedPointTo_fromSpecStalk ψ'') hsurj
  have h_step_26005 : ∀ a : F, r.hom (algebraMap F C'.field a) = algebraMap F C.field a := by
    have aux_sym_8786 := scheme_eq_lem_98 C'.X C'.hom
    have h2 : Spec.map r ≫ Spec.map (CommRingCat.ofHom (aux_sym_391 C'.hom)) =
        spec (algebraMap F C.field) := by
      rw [← h_step_6078, ← hr, Category.assoc]
      congr 1
      exact aux_sym_8786.symm
    have h3 : CommRingCat.ofHom (aux_sym_391 C'.hom) ≫ r =
        CommRingCat.ofHom (algebraMap F C.field) :=
      Spec.map_injective (by rw [Spec.map_comp]; exact h2)
    intro a
    exact congrArg (fun g => g.hom a) h3
  let ρ : C'.field →+* C.field := r.hom
  let τ : C'.field ≃ₐ[F] C.field :=
    AlgEquiv.ofBijective { ρ with commutes' := h_step_26005 } ⟨ρ.injective, hrs⟩
  obtain ⟨f, hf1, hf2⟩ := B.aux_sym_2684 F C C' τ.toAlgHom
  obtain ⟨f', h_step_43662, h_step_10302⟩ := B.aux_sym_2684 F C' C τ.symm.toAlgHom
  have _ := of_scheme_lem_229 C.X
  have _ := of_scheme_lem_229 C'.X
  have hff' : f ≫ f' = 𝟙 C.X := by
    refine ext_of_isDominant_of_isSeparated C.hom
      (by rw [Category.assoc, h_step_43662, hf1, Category.id_comp])
      (C.X.fromSpecStalk (genericPoint C.X)) ?_
    rw [reassoc_of% hf2, h_step_10302, ← Category.assoc, ← Spec.map_comp, Category.comp_id]
    have : CommRingCat.ofHom τ.symm.toAlgHom.toRingHom ≫ CommRingCat.ofHom τ.toAlgHom.toRingHom =
        𝟙 _ := by
      ext x
      simp
    rw [this, Spec.map_id]
    exact Category.id_comp _
  have h_step_29966 : f' ≫ f = 𝟙 C'.X := by
    refine ext_of_isDominant_of_isSeparated C'.hom
      (by rw [Category.assoc, hf1, h_step_43662, Category.id_comp])
      (C'.X.fromSpecStalk (genericPoint C'.X)) ?_
    rw [reassoc_of% h_step_10302, hf2, ← Category.assoc, ← Spec.map_comp, Category.comp_id]
    have : CommRingCat.ofHom τ.toAlgHom.toRingHom ≫ CommRingCat.ofHom τ.symm.toAlgHom.toRingHom =
        𝟙 _ := by
      ext x
      simp
    rw [this, Spec.map_id]
    exact Category.id_comp _
  have _ : IsIso f := ⟨⟨f', hff', h_step_29966⟩⟩
  refine ⟨f ≫ e.hom ≫ i', ?_, ?_⟩
  · have aux_sym_10582 : IsPullback (f ≫ e.hom) C.hom G'.t (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.assoc, he, hf1, Category.comp_id]⟩
    have := aux_sym_10582.paste_horiz hpb
    simpa only [Category.assoc, Category.id_comp] using this
  · rw [reassoc_of% hf2]
    have : CommRingCat.ofHom τ.toAlgHom.toRingHom = r := by
      ext x
      rfl
    rw [this, reassoc_of% hr]
    exact h_step_40808

end AuxNs4826

theorem AuxNs4826 : auxDef_14055 := by
  exact AuxNs4826.aux_sym_8590

end aux_sym_5167.AuxNs2369
