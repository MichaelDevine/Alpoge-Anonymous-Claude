import Proofs.SchemesCurves.ArtinGaloisNs2366SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522IsomorphicPart2

section

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

open AlgebraicGeometry CategoryTheory NumberField

structure WittSubspaceNs1084 {K : Type} [Field K] (X : Over (Spec (.of K))) (ι : Type) where
  domain : ι → X.left.Opens
  ratio : ∀ j, ι → Γ(X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → mvpolyPolyDef_778 P (domain j) (ratio j k) = mvpolyPolyDef_778 P (domain j)
      (ratio j i) * mvpolyPolyDef_778 P (domain i) (ratio i k)
  generate : ∀ j (s : Γ(X.left, domain j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : schemesCurvesDef_806 e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      mvpolyPolyDef_778 P.left (domain j) s = p.eval₂ e fun i => mvpolyPolyDef_778 P.left (domain j) (ratio j i)

def WittSubspaceNs1084.SchemesCurvesNs414 {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : WittSubspaceNs1084 X ι)
    {R : Type}
    [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.domain j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * mvpolyPolyDef_778 P (c.domain j) (c.ratio j i)

def SchemesCurvesNs802 (H : ℕ) {K : schemesCurvesDef_174} (p : K → Prop) (A : SchemesCurvesStruct128 K) : Prop :=
  ∃ m ≤ H, ∃ d ≤ H, ∃ (c : WittSubspaceNs1084 A.X (Fin m)) (o : Fin m → K) (S : Set ((Fin d → Fin m) → K)),
    c.SchemesCurvesNs414 (0 : SchemesCurvesStruct194 A).schemesCurvesDef (fun i => o i) ∧ (∀ i, p (o i)) ∧
      (∀ Q ∈ S, ∀ μ, p (Q μ)) ∧
      ∀ y : Fin m → ArtinGaloisStruct462, (∃ P : SchemesCurvesStruct194 A, c.SchemesCurvesNs414 P.schemesCurvesDef y) ↔
        y ≠ 0 ∧ ∀ Q ∈ S, ∑ μ, (Q μ : ArtinGaloisStruct462) * ∏ j, y (μ j) = 0

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.ArtinGaloisNs2366
namespace CoreArithmeticNs2522

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

private theorem schemes_curves_eq_of_scheme_lem_114 {Y Z : Scheme.{0}} [IsIntegral Y] (y : Y ⟶ Spec (.of ArtinGaloisStruct462))
    [UniversallyClosed y]
    {W : Z.Opens} (hW : IsAffineOpen W) {g : Y ⟶ Z} (hg : Set.range g ⊆ W)
      {s s' : Spec (.of ArtinGaloisStruct462) ⟶ Y}
    (hs : s ≫ y = 𝟙 _) (hs' : s' ≫ y = 𝟙 _) : s ≫ g = s' ≫ g := by
  have : IsAffine W := hW
  have combinatorics_graph_eq_lem_462 := (IsAlgClosed.ringHom_bijective_of_isIntegral _ (RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _
      (Scheme.ΓSpecIso (.of ArtinGaloisStruct462)).symm.commRingCatIsoToRingEquiv.surjective)
    (isIntegral_appTop_of_universallyClosed y))).2
  have : Epi y.appTop := ConcreteCategory.epi_of_surjective _ (Function.Surjective.of_comp combinatorics_graph_eq_lem_462)
  rw [← IsOpenImmersion.lift_fac W.ι g (by rwa [W.range_ι]), ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ W.ι) (ext_of_isAffine ?_)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    (cancel_epi y.appTop).1 (show _ ≫ s.appTop = _ ≫ s'.appTop by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hs, hs'])]

variable {K : schemesCurvesDef_174} {A B : SchemesCurvesStruct128 K}

theorem schemes_curves_eq_lem_2430 {δ : A.X ⊗ A.X ⟶ B.X} (left : η ▷ A.X ≫ δ = 1)
    (right : lift (𝟙 _) 1 ≫ δ = 1) : δ = 1 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have : UniversallyClosed (fst A.X A.X).left :=
    inferInstanceAs (UniversallyClosed (pullback.fst A.X.hom A.X.hom))
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨_, ⟨W, hW, rfl⟩, mem, -⟩ := B.X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (η[B.X].left o)) isOpen_univ
  let V : A.X.left.Opens :=
    ⟨_, ((fst A.X A.X).left.isClosedMap _ (δ.left ⁻¹ᵁ W).isOpen.isClosed_compl).isOpen_compl⟩
  have origin : η[A.X].left o ∈ V := by
    rintro ⟨z, hz, e⟩
    obtain ⟨z, rfl⟩ : z ∈ Set.range (η[A.X] ▷ A.X).left := by
      rw [Over.whiskerRight_left, Scheme.Pullback.range_map]
      exact ⟨⟨o, e.symm⟩, _, rfl⟩
    refine hz (show (η ▷ A.X ≫ δ).left z ∈ W from ?_)
    rw [left]
    exact Set.mem_of_eq_of_mem (congrArg η[B.X].left
      (Subsingleton.elim (α := Spec (.of K)) ((toUnit (𝟙_ _ ⊗ A.X)).left z) o)) mem
  have : IsDominant ((fst A.X A.X).left ⁻¹ᵁ V).ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact (TopologicalSpace.Opens.isOpen _).dense ⟨(lift η[A.X] η[A.X]).left o,
      show (lift η[A.X] η[A.X] ≫ fst _ _).left o ∈ V by rwa [lift_fst]⟩⟩
  have base := (Over.w δ).trans (Over.w (1 : _ ⟶ B.X)).symm
  refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated B.X.hom base
    ((fst A.X A.X).left ⁻¹ᵁ V).ι
    (schemes_curves_eq_of_scheme_lem_172 (schemes_curves_eq_lem_2776 (algebraMap K ArtinGaloisStruct462)
      (A.X ⊗ A.X)) (Scheme.Opens.ι _) B.X.hom
      (by rw [Category.assoc, Category.assoc, base]) fun q ⟨Q, hQ⟩ => ?_))
  replace hQ : Q.left = q ≫ _ := hQ
  rw [← Category.assoc, ← Category.assoc, ← hQ]
  have : IsIntegral (schemesCurvesDef_806 (algebraMap K ArtinGaloisStruct462) ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (pullback (X := Spec (.of ArtinGaloisStruct462)) (schemesCurvesDef_142 (algebraMap K ArtinGaloisStruct462))
      A.X.hom))
  have : UniversallyClosed (fst (schemesCurvesDef_806 (algebraMap K ArtinGaloisStruct462)) A.X).left :=
    inferInstanceAs (UniversallyClosed (pullback.fst _ A.X.hom))
  have := schemes_curves_eq_of_scheme_lem_114 (fst (schemesCurvesDef_806 (algebraMap K ArtinGaloisStruct462)) A.X).left hW
    (g := ((Q ≫ fst _ _) ▷ A.X ≫ δ).left) (by
      rintro _ ⟨z, rfl⟩
      refine by_contra fun hz => (q ((fst _ A.X).left z)).2 ⟨((Q ≫ fst _ _) ▷ A.X).left z, hz, ?_⟩
      exact (congrArg (·.left z) (whiskerRight_fst (Q ≫ fst A.X A.X) A.X)).trans
        (congrArg (fun f : Spec (.of ArtinGaloisStruct462) ⟶ _ =>
          (fst A.X A.X).left (f ((fst (schemesCurvesDef_806 (algebraMap K ArtinGaloisStruct462)) A.X).left z))) hQ))
    (congrArg Over.Hom.left (lift_fst (𝟙 _) (Q ≫ snd A.X A.X))) (congrArg Over.Hom.left
      (lift_fst (𝟙 _) (1 : _ ⟶ A.X)))
  rw [← Over.comp_left, ← Over.comp_left, lift_whiskerRight_assoc, lift_whiskerRight_assoc,
    Category.id_comp,
    lift_comp_fst_snd, show lift (Q ≫ fst _ _) 1 = (Q ≫ fst _ _) ≫ lift (𝟙 A.X) 1 by
      simp, Category.assoc, right,
    comp_one] at this
  exact this.trans (congrArg Over.Hom.left (comp_one (M := B.X) Q).symm)

variable {I : Type}

theorem artin_galois_eq_lem_14 (c : WittSubspaceNs1084 A.X I) (c' : WittSubspaceNs1084 B.X I)
    (h : ∀ (y : I → ArtinGaloisStruct462) (P : SchemesCurvesStruct194 A), c.SchemesCurvesNs414 P.schemesCurvesDef y →
      ∃ Q : SchemesCurvesStruct194 B, c'.SchemesCurvesNs414 Q.schemesCurvesDef y) :
    ∃ f : A.X ⟶ B.X, ∀ (y : I → ArtinGaloisStruct462) (P : SchemesCurvesStruct194 A) (Q : SchemesCurvesStruct194 B),
      c.SchemesCurvesNs414 P.schemesCurvesDef y → c'.SchemesCurvesNs414 Q.schemesCurvesDef y →
      P.schemesCurvesDef_356 ≫ f = Q.schemesCurvesDef_356 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  let d : SchemesCurvesNs208 A.X I := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  let d' : SchemesCurvesNs208 B.X I := ⟨c'.1, c'.2, c'.3, c'.4, c'.5, c'.6, c'.7, c'.8⟩
  choose x hx using fun P : SchemesCurvesStruct194 A => d.matrix_linear_exists_lem_1376 P.schemesCurvesDef
  choose φ hφ using fun P => h _ P (hx P)
  have key {P : SchemesCurvesStruct194 A} {y} (k : d.SchemesCurvesNs540 P.schemesCurvesDef y) :
    d'.SchemesCurvesNs540 (φ P).schemesCurvesDef y :=
    (SchemesCurvesNs208.SchemesCurvesNs540.schemes_curves_eq_lem_2854 d' (hφ P)).2 ((SchemesCurvesNs208.SchemesCurvesNs540.schemes_curves_eq_lem_2854 d
      (hx P)).1 k)
  obtain ⟨f, hf⟩ :=
    schemes_curves_eq_lem_2216 (S := Set.univ) d' (Set.image_univ ▸ schemes_curves_eq_lem_2776
    (algebraMap K ArtinGaloisStruct462) A.X)
    (fun P => (φ P.1).schemesCurvesDef_356) fun P => (hx P.1).elim fun j k => ⟨_, c.ratio j, k.1, fun Q m =>
      key (P := Q.1) (by
      have one : mvpolyPolyDef_778 Q.1.left _ (c.ratio j j) = (1 : ArtinGaloisStruct462) := by
        rw [c.ratio_self]
        exact (schemes_curves_eq_lem_514 m _).trans (map_one _)
      exact ⟨j, m, .of_mul_eq_one 1 ((_root_.mul_one _).trans one), fun i =>
        ((congrArg (· * _) one).trans (_root_.one_mul _)).symm⟩)⟩
  exact ⟨f, fun y P Q k k' => (hf ⟨P.schemesCurvesDef_356, trivial⟩).trans (SchemesCurvesNs208.SchemesCurvesNs540.ext d'
    (key k) k')⟩

theorem schemes_curves_prop_lem_506 (c : WittSubspaceNs1084 A.X I) (c' : WittSubspaceNs1084 B.X I)
    (h : ∀ y : I → ArtinGaloisStruct462, (∃ P : SchemesCurvesStruct194 A, c.SchemesCurvesNs414 P.schemesCurvesDef y) ↔
      ∃ Q : SchemesCurvesStruct194 B, c'.SchemesCurvesNs414 Q.schemesCurvesDef y) {o : I → ArtinGaloisStruct462}
    (zero : c.SchemesCurvesNs414 (0 : SchemesCurvesStruct194 A).schemesCurvesDef o) (zero' : c'.SchemesCurvesNs414
      (0 : SchemesCurvesStruct194 B).schemesCurvesDef o) : Isomorphic A B := by
  obtain ⟨f, hf⟩ := artin_galois_eq_lem_14 c c' fun y P k => (h y).1 ⟨P, k⟩
  obtain ⟨g, hg⟩ := artin_galois_eq_lem_14 c' c fun y P k => (h y).2 ⟨P, k⟩
  have ext {T : Over (Spec (.of K))} [IsReduced T.left] [LocallyOfFiniteType T.hom]
    {C : SchemesCurvesStruct128 K} {u v : T ⟶ C.X}
      (k : ∀ P : schemesCurvesDef_806 (algebraMap K ArtinGaloisStruct462) ⟶ T, P ≫ u = P ≫ v) : u = v :=
    schemes_curves_eq_lem_1340 (S := Set.univ) (Set.image_univ ▸ schemes_curves_eq_lem_2776
      (algebraMap K ArtinGaloisStruct462) T) fun P _ => k P
  have point {C : SchemesCurvesStruct128 K} (d : WittSubspaceNs1084 C.X I) (P : SchemesCurvesStruct194 C) :
    ∃ y, d.SchemesCurvesNs414 P.schemesCurvesDef y :=
    SchemesCurvesNs208.matrix_linear_exists_lem_1376 ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8⟩ P.schemesCurvesDef
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  have one : (1 : A.X ⟶ A.X) ≫ f = 1 := ext fun P => by
    rw [← Category.assoc, comp_one, comp_one]
    exact hf o 0 0 zero zero'
  have unit : η[A.X] ≫ f = 1 := by
    rw [← comp_one η[A.X], ← one, ← Category.assoc, comp_one, one_eq_one]
  have mul := schemes_curves_eq_lem_2430 (δ := (μ ≫ f) / (fst _ _ ≫ f * snd _ _ ≫ f))
    (by simp [GrpObj.comp_div, comp_mul, unit, leftUnitor_hom])
    (by simp [GrpObj.comp_div, comp_mul, one, ← Hom.mul_def, ← Category.assoc])
  refine ⟨⟨f, g, ext fun P => ?_, ext fun Q => ?_⟩,
    .mk' (fun P => Additive.ofMul (P.schemesCurvesDef_356 ≫ f)) fun P Q => ?_,
    fun _ => rfl⟩
  · obtain ⟨y, k⟩ := point c P
    obtain ⟨Q, k'⟩ := (h y).1 ⟨P, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (hf y P Q k k')).trans
      (hg y Q P k' k))
  · obtain ⟨y, k⟩ := point c' Q
    obtain ⟨P, k'⟩ := (h y).2 ⟨Q, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (hg y Q P k k')).trans
      (hf y P Q k' k))
  change (P.schemesCurvesDef_356 * Q.schemesCurvesDef_356) ≫ f = P.schemesCurvesDef_356 ≫ f * Q.schemesCurvesDef_356 ≫ f
  rw [Hom.mul_def, Category.assoc, div_eq_one.1 mul, comp_mul, lift_fst_assoc, lift_snd_assoc]

end CoreArithmeticNs2522

end
