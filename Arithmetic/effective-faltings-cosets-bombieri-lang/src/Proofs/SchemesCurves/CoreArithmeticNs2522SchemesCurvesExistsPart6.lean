import Proofs.SchemesCurves.CoreArithmeticNs2522MatrixMatrix74
import Proofs.WittSubspace.CoreArithmeticNs2522LogHeightExistsPart2

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24
namespace CoreArithmeticNs2522

open IntermediateField CategoryTheory AlgebraicGeometry Limits

def IsSchemesCurvesExistsPred12 : Prop :=
  ∀ (K : schemesCurvesDef_174) (A : SchemesCurvesStruct128 K) (P : SchemesCurvesStruct194 A), (∀ s : primeDef_36 K,
  s • P = P) →
  ∃ Q : SchemesCurvesGaloisNs2 A (RingHom.id K), SchemesCurvesGaloisNs2.schemesCurvesDef_528 A (algebraMap K ArtinGaloisStruct462) rfl Q = P

def IsNcardAbsExistsPred46 : Prop :=
  ∀ g n : ℕ, n ≠ 0 → ∃ (K : schemesCurvesDef_174) (_ : NumberField K) (A : SchemesCurvesStruct128 K),
  schemesCurvesDef_674 A = g ∧
  {P : SchemesCurvesGaloisNs2 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

theorem schemes_curves_eq_lem_3646 : IsSchemesCurvesExistsPred12 := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of ArtinGaloisStruct462)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top
    (P.schemesCurvesDef x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.schemesCurvesDef (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.schemesCurvesDef := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K ArtinGaloisStruct462) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.schemesCurvesDef_356)
  have mem (z : R) : a z ∈ K := artin_galois_mem_lem_442 K fun s => by
    have k : schemesCurvesDef_142 (s.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) ≫ P.schemesCurvesDef = P.schemesCurvesDef :=
      congrArg SchemesCurvesGaloisNs2.schemesCurvesDef (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of ArtinGaloisStruct462 => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), SchemesCurvesGaloisNs2.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of ArtinGaloisStruct462 => f y) hab)))
  · change schemesCurvesDef_142 (algebraMap K ArtinGaloisStruct462) ≫ Spec.map c ≫ j = P.schemesCurvesDef
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : SchemesCurvesStruct128 K)
    (i : L →+* R)

noncomputable def schemesCurvesDef_38 : SchemesCurvesStruct128 L where
  X := (Over.pullback (schemesCurvesDef_142 j)).obj A.X
  grp := ((Over.pullback (schemesCurvesDef_142 j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (schemesCurvesDef_142 j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (schemesCurvesDef_142 j)))

theorem schemes_curves_eq_lem_2656 :
    ∃ u : SchemesCurvesGaloisNs2 A (i.comp j) ≃+ SchemesCurvesGaloisNs2 (schemesCurvesDef_38 j A) i,
    ∀ P, (u P).schemesCurvesDef ≫ pullback.fst A.X.hom (schemesCurvesDef_142 j) = P.schemesCurvesDef := by
  have comp : schemesCurvesDef_142 (i.comp j) = schemesCurvesDef_142 i ≫ schemesCurvesDef_142 j := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : schemesCurvesDef_806 i ⟶ (Over.pullback (schemesCurvesDef_142 j)).obj (schemesCurvesDef_806 (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (schemesCurvesDef_142 i) ((Category.id_comp _).trans comp))
      (pullback.lift_snd ..)
  let u : SchemesCurvesGaloisNs2 A (i.comp j) →+ SchemesCurvesGaloisNs2 (schemesCurvesDef_38 j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (schemesCurvesDef_142 j)).map P.schemesCurvesDef_356)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (schemesCurvesDef_142 j)) P.schemesCurvesDef_356
        Q.schemesCurvesDef_356)).trans
        (MonObj.comp_mul (M := (schemesCurvesDef_38 j A).X) ..)
  have fst (P) : (u P).schemesCurvesDef ≫ pullback.fst A.X.hom (schemesCurvesDef_142 j) = P.schemesCurvesDef := by
    change (pullback.lift (𝟙 _) (schemesCurvesDef_142 i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => SchemesCurvesGaloisNs2.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.schemesCurvesDef ≫ pullback.fst A.X.hom (schemesCurvesDef_142 j)) ?_),
      SchemesCurvesGaloisNs2.ext (pullback.hom_ext (fst _) ((Over.w (SchemesCurvesGaloisNs2.schemesCurvesDef_356 _)).trans
        (Over.w Q.schemesCurvesDef_356).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.schemesCurvesDef ≫ ·) pullback.condition).trans
    ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ schemesCurvesDef_142 j) (Over.w Q.schemesCurvesDef_356)).trans comp.symm

end

theorem ncard_abs_eq_zero_lem_8 {K : schemesCurvesDef_174} (A : SchemesCurvesStruct128 K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : SchemesCurvesStruct194 A | n • P = 0}.encard = (n ^ (2 * schemesCurvesDef_674 A) : ℕ) := by
  have e : {P : SchemesCurvesStruct194 A | n • P = 0}.ncard = n ^ (2 * schemesCurvesDef_674 A) :=
    (matrix_eq_lem_1900 K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem ncard_abs_eq_zero_lem_10 {K : schemesCurvesDef_174} (A : SchemesCurvesStruct128 K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : SchemesCurvesStruct194 A, n • P = 0 → ∀ s : primeDef_36 K, s • P = P) :
    {P : SchemesCurvesGaloisNs2 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * schemesCurvesDef_674 A) : ℕ) := by
  let f : SchemesCurvesGaloisNs2 A (RingHom.id K) →+ SchemesCurvesStruct194 A :=
    SchemesCurvesGaloisNs2.schemesCurvesDef_528 A (algebraMap K ArtinGaloisStruct462) rfl
  have inj : Function.Injective f :=
    inj_prop_lem_244 ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K ArtinGaloisStruct462) (algebraMap K ArtinGaloisStruct462) rfl
  rw [← ncard_abs_eq_zero_lem_8 A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := schemes_curves_eq_lem_3646 K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem schemes_curves_eq_lem_1040 : IsNcardAbsExistsPred46 := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := matrix_linear_eq_lem_10984 g
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := schemes_curves_mem_lem_170 (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (ncard_abs_eq_zero_lem_8 A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set ArtinGaloisStruct462)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : schemesCurvesDef_174 := K ⊔ adjoin ℚ (Z : Set ArtinGaloisStruct462)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : SchemesCurvesStruct194 A ≃+ SchemesCurvesStruct194 (schemesCurvesDef_38 j A), _ :=
    schemes_curves_eq_lem_2656 j A (algebraMap L ArtinGaloisStruct462)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have statement_type_bridge : schemesCurvesDef_674 (schemesCurvesDef_38 j A) = schemesCurvesDef_674 A := by
    have e := ncard_abs_eq_zero_lem_8 (schemesCurvesDef_38 j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero,
        ncard_abs_eq_zero_lem_8 A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, schemesCurvesDef_38 j A, statement_type_bridge,
    statement_type_bridge ▸ ncard_abs_eq_zero_lem_10 _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : schemesCurvesDef_142 (s.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) ≫ P.schemesCurvesDef = P.schemesCurvesDef :=
    congrArg SchemesCurvesPointsNs2.schemesCurvesDef
    (IsConvexMeasureExistsPred82 ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine SchemesCurvesGaloisNs2.ext (pullback.hom_ext ?_ ((Over.w (SchemesCurvesGaloisNs2.schemesCurvesDef_356 _)).trans
    (Over.w (SchemesCurvesGaloisNs2.schemesCurvesDef_356 _)).symm))
  exact ((Category.assoc (schemesCurvesDef_142 (s.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462)) _ _).trans
    (congrArg (schemesCurvesDef_142 (s.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

open CategoryTheory AlgebraicGeometry Limits

private theorem abs_le_lem_20 {F : Type} [Field F] (A : SchemesCurvesStruct128 F) {g : ℕ}
    (hg : topologicalKrullDim A.X.left ≤ g) : schemesCurvesDef_674 A ≤ g := by
  unfold schemesCurvesDef_674
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem schemes_curves_eq_lem_1290 {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : SchemesCurvesStruct128 F) :
    schemesCurvesDef_674 (schemesCurvesDef_38 φ.toRingHom A) = schemesCurvesDef_674 A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (schemesCurvesDef_142 φ.toRingHom) : Scheme) =
    topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (schemesCurvesDef_142 φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem ncard_abs_le_of_inj_lem {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem ncard_abs_le_lem_66 {F K : Type} [Field F] [Field K] (j : F →+* K)
    [Epi (schemesCurvesDef_142 j)] (A : SchemesCurvesStruct128 F) :
    {P : SchemesCurvesGaloisNs2 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : SchemesCurvesGaloisNs2 (schemesCurvesDef_38 j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := schemes_curves_eq_lem_2656 j A (RingHom.id K)
  refine le_trans (ncard_abs_le_of_inj_lem
    (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A (i := RingHom.id F) (i' :=
      (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => SchemesCurvesGaloisNs2.ext ?_) (ncard_abs_le_of_inj_lem u.toAddMonoidHom u.injective)
  have k : schemesCurvesDef_142 j ≫ P.schemesCurvesDef = schemesCurvesDef_142 j ≫ Q.schemesCurvesDef :=
    congrArg SchemesCurvesGaloisNs2.schemesCurvesDef e
  exact (cancel_epi _).1 k

private theorem ncard_abs_le_lem_24 {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : SchemesCurvesStruct128 F) :
    {P : SchemesCurvesGaloisNs2 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : SchemesCurvesGaloisNs2 (schemesCurvesDef_38 φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder
        P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact ncard_abs_le_lem_66 φ.toRingHom A

theorem SchemesCurvesNs338.ncard_abs_le_of_finrank_lem {g d t : ℕ} (h : SchemesCurvesNs338 g d t) (F : Type) [Field F]
    [NumberField F] (A : SchemesCurvesStruct128 F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : SchemesCurvesGaloisNs2 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : schemesCurvesDef_174, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] ArtinGaloisStruct462).fieldRange,
      ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] ArtinGaloisStruct462)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (ncard_abs_le_lem_24 φ.toRingEquiv A).trans
    (h K _ hK ((schemes_curves_eq_lem_1290 φ.toRingEquiv A).trans_le (abs_le_lem_20 A hg))).1

end CoreArithmeticNs2522

end
