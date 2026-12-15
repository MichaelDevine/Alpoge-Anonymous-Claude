import Proofs.CoreArithmetic.CoreArithmeticNs2522SchemesCurvesNs338
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixExistsPred152
import Proofs.CoreArithmetic.PolynomialRingsNs410Sum10
import Proofs.CoreArithmetic.PolynomialRingsNs606CoreArithmeticFinite

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 IntermediateField CategoryTheory AlgebraicGeometry Limits

def IsSchemesCurvesExistsPred12 : Prop := ∀ (K : AlgClosureLoc10) (A : SchemesCurvesNs602 K) (P : CoreArithmeticNs1034 A), (∀ s : CoreArithmeticNs92 K, s • P = P) →
  ∃ Q : ArtinGaloisNs1088 A (RingHom.id K), ArtinGaloisNs1088.map A (algebraMap K AlgebraicNumbers) rfl Q = P

def IsNcardAbsExistsPred46 : Prop := ∀ g n : ℕ, n ≠ 0 → ∃ (K : AlgClosureLoc10) (_ : NumberField K) (A : SchemesCurvesNs602 K), dim A = g ∧
  {P : ArtinGaloisNs1088 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

def IsSchemesCurvesExistsPred44 : Prop := ∀ g ≠ 0, ∀ t, ∃ d, ¬ SchemesCurvesNs338 g d t

theorem schemes_curves_eq_lem_3646 : IsSchemesCurvesExistsPred12 := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of AlgebraicNumbers)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top (P.artinGaloisDef_16 x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.artinGaloisDef_16 (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.artinGaloisDef_16 := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K AlgebraicNumbers) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.hom)
  have mem (z : R) : a z ∈ K := ArtinGaloisNs790.CoreArithmeticNs3146.artin_galois_mem_lem_1382 K fun s => by
    have k : specMap (s.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ P.artinGaloisDef_16 = P.artinGaloisDef_16 := congrArg ArtinGaloisNs1088.artinGaloisDef_16 (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of AlgebraicNumbers => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), ArtinGaloisNs1088.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of AlgebraicNumbers => f y) hab)))
  · change specMap (algebraMap K AlgebraicNumbers) ≫ Spec.map c ≫ j = P.artinGaloisDef_16
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : SchemesCurvesNs602 K) (i : L →+* R)

noncomputable def schemesCurvesDef_38 : SchemesCurvesNs602 L where
  X := (Over.pullback (specMap j)).obj A.X
  grp := ((Over.pullback (specMap j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (specMap j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (specMap j)))

theorem schemes_curves_eq_lem_2656 : ∃ u : ArtinGaloisNs1088 A (i.comp j) ≃+ ArtinGaloisNs1088 (schemesCurvesDef_38 j A) i,
    ∀ P, (u P).artinGaloisDef_16 ≫ pullback.fst A.X.hom (specMap j) = P.artinGaloisDef_16 := by
  have comp : specMap (i.comp j) = specMap i ≫ specMap j := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : spec i ⟶ (Over.pullback (specMap j)).obj (spec (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (specMap i) ((Category.id_comp _).trans comp)) (pullback.lift_snd ..)
  let u : ArtinGaloisNs1088 A (i.comp j) →+ ArtinGaloisNs1088 (schemesCurvesDef_38 j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (specMap j)).map P.hom)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (specMap j)) P.hom Q.hom)).trans
        (MonObj.comp_mul (M := (schemesCurvesDef_38 j A).X) ..)
  have fst (P) : (u P).artinGaloisDef_16 ≫ pullback.fst A.X.hom (specMap j) = P.artinGaloisDef_16 := by
    change (pullback.lift (𝟙 _) (specMap i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => ArtinGaloisNs1088.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.artinGaloisDef_16 ≫ pullback.fst A.X.hom (specMap j)) ?_),
      ArtinGaloisNs1088.ext (pullback.hom_ext (fst _) ((Over.w (ArtinGaloisNs1088.hom _)).trans (Over.w Q.hom).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.artinGaloisDef_16 ≫ ·) pullback.condition).trans ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ specMap j) (Over.w Q.hom)).trans comp.symm

end

theorem ncard_abs_eq_zero_lem_8 {K : AlgClosureLoc10} (A : SchemesCurvesNs602 K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : CoreArithmeticNs1034 A | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  have e : {P : CoreArithmeticNs1034 A | n • P = 0}.ncard = n ^ (2 * dim A) :=
    (PolynomialRingsNs410.sumDef_10 K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem ncard_abs_eq_zero_lem_10 {K : AlgClosureLoc10} (A : SchemesCurvesNs602 K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : CoreArithmeticNs1034 A, n • P = 0 → ∀ s : CoreArithmeticNs92 K, s • P = P) :
    {P : ArtinGaloisNs1088 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  let f : ArtinGaloisNs1088 A (RingHom.id K) →+ CoreArithmeticNs1034 A := ArtinGaloisNs1088.map A (algebraMap K AlgebraicNumbers) rfl
  have inj : Function.Injective f := SchemesCurvesNs36.inj_prop_lem_106 ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K AlgebraicNumbers) (algebraMap K AlgebraicNumbers) rfl
  rw [← ncard_abs_eq_zero_lem_8 A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := schemes_curves_eq_lem_3646 K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem schemes_curves_eq_lem_1040 : IsNcardAbsExistsPred46 := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := matrix_linear_eq_lem_10984 g
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := SchemesCurvesNs36.PolynomialRingsNs606.core_arithmetic_mem_lem_1274 (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (ncard_abs_eq_zero_lem_8 A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set AlgebraicNumbers)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : AlgClosureLoc10 := K ⊔ adjoin ℚ (Z : Set AlgebraicNumbers)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : CoreArithmeticNs1034 A ≃+ CoreArithmeticNs1034 (schemesCurvesDef_38 j A), _ := schemes_curves_eq_lem_2656 j A (algebraMap L AlgebraicNumbers)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have statement_type_bridge : dim (schemesCurvesDef_38 j A) = dim A := by
    have e := ncard_abs_eq_zero_lem_8 (schemesCurvesDef_38 j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero, ncard_abs_eq_zero_lem_8 A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, schemesCurvesDef_38 j A, statement_type_bridge, statement_type_bridge ▸ ncard_abs_eq_zero_lem_10 _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : specMap (s.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ P.artinGaloisDef_16 = P.artinGaloisDef_16 := congrArg SchemesCurvesNs36.ArtinGaloisNs1088.artinGaloisDef_16
    (IsConvexMeasureExistsPred82 ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine ArtinGaloisNs1088.ext (pullback.hom_ext ?_ ((Over.w (ArtinGaloisNs1088.hom _)).trans (Over.w (ArtinGaloisNs1088.hom _)).symm))
  exact ((Category.assoc (specMap (s.1 : AlgebraicNumbers →+* AlgebraicNumbers)) _ _).trans
    (congrArg (specMap (s.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

theorem schemes_curves_eq_lem_3932 : IsSchemesCurvesExistsPred44 := by
  intro g g₀ t
  obtain ⟨K, _, A, hA, e⟩ := schemes_curves_eq_lem_1040 g (t + 1) t.succ_ne_zero
  refine ⟨Module.finrank ℚ K, fun h =>
    (Nat.le_self_pow (mul_ne_zero two_ne_zero g₀) (t + 1)).not_gt (Nat.lt_succ_of_le ?_)⟩
  exact Nat.cast_le.1 (e.symm.trans_le ((Set.encard_le_encard fun P hP =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, t.succ_pos, hP⟩).trans (h K A le_rfl hA.le).1))

end CoreArithmeticNs2522
