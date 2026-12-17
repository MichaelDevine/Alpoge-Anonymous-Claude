import Proofs.Scheme.SchemeNumberFieldMatrix7
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe34

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92
namespace AuxNs4304

open IntermediateField CategoryTheory AlgebraicGeometry Limits

def ringHomAlgHomDef_4 : Prop :=
  ∀ (K : intermediateFieldDef_13) (A : SchemeStruct7 K) (P : algHomDef_172 A), (∀ s : auxDef_1946 K,
  s • P = P) →
  ∃ Q : AuxNs3789 A (RingHom.id K), AuxNs3789.ringHomDef_94 A (algebraMap K aux_sym_7787) rfl Q = P

def numberFieldRingHomDef_17 : Prop :=
  ∀ g n : ℕ, n ≠ 0 → ∃ (K : intermediateFieldDef_13) (_ : NumberField K) (A : SchemeStruct7 K),
  auxDef_10826 A = g ∧
  {P : AuxNs3789 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

theorem aux_lem_29693 : ringHomAlgHomDef_4 := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of aux_sym_7787)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top
    (P.schemeRingHomDef x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.schemeRingHomDef (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.schemeRingHomDef := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K aux_sym_7787) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.aux_sym_4280)
  have mem (z : R) : a z ∈ K := aux_mem_lem_904 K fun s => by
    have k : schemeRingHomDef_6 (s.1 : aux_sym_7787 →+* aux_sym_7787) ≫ P.schemeRingHomDef = P.schemeRingHomDef :=
      congrArg AuxNs3789.schemeRingHomDef (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of aux_sym_7787 => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), AuxNs3789.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of aux_sym_7787 => f y) hab)))
  · change schemeRingHomDef_6 (algebraMap K aux_sym_7787) ≫ Spec.map c ≫ j = P.schemeRingHomDef
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : SchemeStruct7 K)
    (i : L →+* R)

noncomputable def auxDef_276 : SchemeStruct7 L where
  X := (Over.pullback (schemeRingHomDef_6 j)).obj A.X
  grp := ((Over.pullback (schemeRingHomDef_6 j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (schemeRingHomDef_6 j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (schemeRingHomDef_6 j)))

theorem aux_eq_lem_10854 :
    ∃ u : AuxNs3789 A (i.comp j) ≃+ AuxNs3789 (auxDef_276 j A) i,
    ∀ P, (u P).schemeRingHomDef ≫ pullback.fst A.X.hom (schemeRingHomDef_6 j) = P.schemeRingHomDef := by
  have comp : schemeRingHomDef_6 (i.comp j) = schemeRingHomDef_6 i ≫ schemeRingHomDef_6 j := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : schemeRingHomDef_29 i ⟶ (Over.pullback (schemeRingHomDef_6 j)).obj (schemeRingHomDef_29 (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (schemeRingHomDef_6 i) ((Category.id_comp _).trans comp))
      (pullback.lift_snd ..)
  let u : AuxNs3789 A (i.comp j) →+ AuxNs3789 (auxDef_276 j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (schemeRingHomDef_6 j)).map P.aux_sym_4280)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (schemeRingHomDef_6 j)) P.aux_sym_4280
        Q.aux_sym_4280)).trans
        (MonObj.comp_mul (M := (auxDef_276 j A).X) ..)
  have fst (P) : (u P).schemeRingHomDef ≫ pullback.fst A.X.hom (schemeRingHomDef_6 j) = P.schemeRingHomDef := by
    change (pullback.lift (𝟙 _) (schemeRingHomDef_6 i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => AuxNs3789.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.schemeRingHomDef ≫ pullback.fst A.X.hom (schemeRingHomDef_6 j)) ?_),
      AuxNs3789.ext (pullback.hom_ext (fst _) ((Over.w (AuxNs3789.aux_sym_4280 _)).trans
        (Over.w Q.aux_sym_4280).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.schemeRingHomDef ≫ ·) pullback.condition).trans
    ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ schemeRingHomDef_6 j) (Over.w Q.aux_sym_4280)).trans comp.symm

end

theorem aux_eq_zero_lem_520 {K : intermediateFieldDef_13} (A : SchemeStruct7 K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : algHomDef_172 A | n • P = 0}.encard = (n ^ (2 * auxDef_10826 A) : ℕ) := by
  have e : {P : algHomDef_172 A | n • P = 0}.ncard = n ^ (2 * auxDef_10826 A) :=
    (aux_lem_20477 K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem ring_hom_eq_zero_lem {K : intermediateFieldDef_13} (A : SchemeStruct7 K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : algHomDef_172 A, n • P = 0 → ∀ s : auxDef_1946 K, s • P = P) :
    {P : AuxNs3789 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * auxDef_10826 A) : ℕ) := by
  let f : AuxNs3789 A (RingHom.id K) →+ algHomDef_172 A :=
    AuxNs3789.ringHomDef_94 A (algebraMap K aux_sym_7787) rfl
  have inj : Function.Injective f :=
    injective_of_ring_hom_lem_10 ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K aux_sym_7787) (algebraMap K aux_sym_7787) rfl
  rw [← aux_eq_zero_lem_520 A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := aux_lem_29693 K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem aux_lem_8557 : numberFieldRingHomDef_17 := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := aux_lem_25979 g
  obtain ⟨Z, aux_sym_5944⟩ := finset_eq_lem_53 (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (aux_eq_zero_lem_520 A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set aux_sym_7787)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : intermediateFieldDef_13 := K ⊔ adjoin ℚ (Z : Set aux_sym_7787)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : algHomDef_172 A ≃+ algHomDef_172 (auxDef_276 j A), _ :=
    aux_eq_lem_10854 j A (algebraMap L aux_sym_7787)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have aux_sym_1626 : auxDef_10826 (auxDef_276 j A) = auxDef_10826 A := by
    have e := aux_eq_zero_lem_520 (auxDef_276 j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero,
        aux_eq_zero_lem_520 A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, auxDef_276 j A, aux_sym_1626,
    aux_sym_1626 ▸ ring_hom_eq_zero_lem _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : schemeRingHomDef_6 (s.1 : aux_sym_7787 →+* aux_sym_7787) ≫ P.schemeRingHomDef = P.schemeRingHomDef :=
    congrArg AuxNs5425.schemeRingHomDef
    (aux_sym_5944 ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine AuxNs3789.ext (pullback.hom_ext ?_ ((Over.w (AuxNs3789.aux_sym_4280 _)).trans
    (Over.w (AuxNs3789.aux_sym_4280 _)).symm))
  exact ((Category.assoc (schemeRingHomDef_6 (s.1 : aux_sym_7787 →+* aux_sym_7787)) _ _).trans
    (congrArg (schemeRingHomDef_6 (s.1 : aux_sym_7787 →+* aux_sym_7787) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326
namespace AuxNs4304

open CategoryTheory AlgebraicGeometry Limits

private theorem aux_le_lem_110 {F : Type} [Field F] (A : SchemeStruct7 F) {g : ℕ}
    (hg : topologicalKrullDim A.X.left ≤ g) : auxDef_10826 A ≤ g := by
  unfold auxDef_10826
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem eq_of_ring_hom_lem_157 {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : SchemeStruct7 F) :
    auxDef_10826 (auxDef_276 φ.toRingHom A) = auxDef_10826 A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (schemeRingHomDef_6 φ.toRingHom) : Scheme) =
    topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (schemeRingHomDef_6 φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem aux_le_lem_3233 {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem ring_hom_le_lem_9 {F K : Type} [Field F] [Field K] (j : F →+* K)
    [Epi (schemeRingHomDef_6 j)] (A : SchemeStruct7 F) :
    {P : AuxNs3789 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : AuxNs3789 (auxDef_276 j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := aux_eq_lem_10854 j A (RingHom.id K)
  refine le_trans (aux_le_lem_3233
    (AuxNs3789.ringHomDef_94 A (i := RingHom.id F) (i' :=
      (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => AuxNs3789.ext ?_) (aux_le_lem_3233 u.toAddMonoidHom u.injective)
  have k : schemeRingHomDef_6 j ≫ P.schemeRingHomDef = schemeRingHomDef_6 j ≫ Q.schemeRingHomDef :=
    congrArg AuxNs3789.schemeRingHomDef e
  exact (cancel_epi _).1 k

private theorem ring_hom_le_lem_6 {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : SchemeStruct7 F) :
    {P : AuxNs3789 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : AuxNs3789 (auxDef_276 φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder
        P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact ring_hom_le_lem_9 φ.toRingHom A

theorem AuxNs2451.aux_le_lem_121 {g d t : ℕ} (h : AuxNs2451 g d t) (F : Type) [Field F]
    [NumberField F] (A : SchemeStruct7 F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : AuxNs3789 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : intermediateFieldDef_13, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] aux_sym_7787).fieldRange,
      ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] aux_sym_7787)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (ring_hom_le_lem_6 φ.toRingEquiv A).trans
    (h K _ hK ((eq_of_ring_hom_lem_157 φ.toRingEquiv A).trans_le (aux_le_lem_110 A hg))).1

end AuxNs4304

end
