import Proofs.Scheme.SchemeMvpolyIdealEq5
import Proofs.NumberField.NumberFieldFinrank14

section

open aux_sym_4781.AuxNs326
namespace AuxNs4304

open AlgebraicGeometry CategoryTheory NumberField

structure AuxNs6103 {K : Type} [Field K] (X : Over (Spec (.of K))) (ι : Type) where
  domain : ι → X.left.Opens
  ratio : ∀ j, ι → Γ(X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  aux_sym_6992 : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → auxDef_7241 P (domain j) (ratio j k) = auxDef_7241 P (domain j)
      (ratio j i) * auxDef_7241 P (domain i) (ratio i k)
  generate : ∀ j (s : Γ(X.left, domain j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : schemeRingHomDef_29 e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      auxDef_7241 P.left (domain j) s = p.eval₂ e fun i => auxDef_7241 P.left (domain j) (ratio j i)

def AuxNs6103.AuxNs2941 {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : AuxNs6103 X ι)
    {R : Type}
    [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.domain j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * auxDef_7241 P (c.domain j) (c.ratio j i)

def AuxNs5695 (H : ℕ) {K : intermediateFieldDef_13} (p : K → Prop) (A : SchemeStruct7 K) : Prop :=
  ∃ m ≤ H, ∃ d ≤ H, ∃ (c : AuxNs6103 A.X (Fin m)) (o : Fin m → K) (S : Set ((Fin d → Fin m) → K)),
    c.AuxNs2941 (0 : algHomDef_172 A).schemeRingHomDef (fun i => o i) ∧ (∀ i, p (o i)) ∧
      (∀ Q ∈ S, ∀ μ, p (Q μ)) ∧
      ∀ y : Fin m → aux_sym_7787, (∃ P : algHomDef_172 A, c.AuxNs2941 P.schemeRingHomDef y) ↔
        y ≠ 0 ∧ ∀ Q ∈ S, ∑ μ, (Q μ : aux_sym_7787) * ∏ j, y (μ j) = 0

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5197
namespace AuxNs4304

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

private theorem eq_of_scheme_lem_60 {Y Z : Scheme.{0}} [IsIntegral Y] (y : Y ⟶ Spec (.of aux_sym_7787))
    [UniversallyClosed y]
    {W : Z.Opens} (hW : IsAffineOpen W) {g : Y ⟶ Z} (hg : Set.range g ⊆ W)
      {s s' : Spec (.of aux_sym_7787) ⟶ Y}
    (hs : s ≫ y = 𝟙 _) (hs' : s' ≫ y = 𝟙 _) : s ≫ g = s' ≫ g := by
  have : IsAffine W := hW
  have aux_sym_1139 := (IsAlgClosed.ringHom_bijective_of_isIntegral _ (RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _
      (Scheme.ΓSpecIso (.of aux_sym_7787)).symm.commRingCatIsoToRingEquiv.surjective)
    (isIntegral_appTop_of_universallyClosed y))).2
  have : Epi y.appTop := ConcreteCategory.epi_of_surjective _ (Function.Surjective.of_comp aux_sym_1139)
  rw [← IsOpenImmersion.lift_fac W.ι g (by rwa [W.range_ι]), ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ W.ι) (ext_of_isAffine ?_)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    (cancel_epi y.appTop).1 (show _ ≫ s.appTop = _ ≫ s'.appTop by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hs, hs'])]

variable {K : intermediateFieldDef_13} {A B : SchemeStruct7 K}

theorem aux_eq_lem_9797 {δ : A.X ⊗ A.X ⟶ B.X} (left : η ▷ A.X ≫ δ = 1)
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
    (eq_of_scheme_lem_87 (of_scheme_ring_hom_lem_5 (algebraMap K aux_sym_7787)
      (A.X ⊗ A.X)) (Scheme.Opens.ι _) B.X.hom
      (by rw [Category.assoc, Category.assoc, base]) fun q ⟨Q, hQ⟩ => ?_))
  replace hQ : Q.left = q ≫ _ := hQ
  rw [← Category.assoc, ← Category.assoc, ← hQ]
  have : IsIntegral (schemeRingHomDef_29 (algebraMap K aux_sym_7787) ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (pullback (X := Spec (.of aux_sym_7787)) (schemeRingHomDef_6 (algebraMap K aux_sym_7787))
      A.X.hom))
  have : UniversallyClosed (fst (schemeRingHomDef_29 (algebraMap K aux_sym_7787)) A.X).left :=
    inferInstanceAs (UniversallyClosed (pullback.fst _ A.X.hom))
  have := eq_of_scheme_lem_60 (fst (schemeRingHomDef_29 (algebraMap K aux_sym_7787)) A.X).left hW
    (g := ((Q ≫ fst _ _) ▷ A.X ≫ δ).left) (by
      rintro _ ⟨z, rfl⟩
      refine by_contra fun hz => (q ((fst _ A.X).left z)).2 ⟨((Q ≫ fst _ _) ▷ A.X).left z, hz, ?_⟩
      exact (congrArg (·.left z) (whiskerRight_fst (Q ≫ fst A.X A.X) A.X)).trans
        (congrArg (fun f : Spec (.of aux_sym_7787) ⟶ _ =>
          (fst A.X A.X).left (f ((fst (schemeRingHomDef_29 (algebraMap K aux_sym_7787)) A.X).left z))) hQ))
    (congrArg Over.Hom.left (lift_fst (𝟙 _) (Q ≫ snd A.X A.X))) (congrArg Over.Hom.left
      (lift_fst (𝟙 _) (1 : _ ⟶ A.X)))
  rw [← Over.comp_left, ← Over.comp_left, lift_whiskerRight_assoc, lift_whiskerRight_assoc,
    Category.id_comp,
    lift_comp_fst_snd, show lift (Q ≫ fst _ _) 1 = (Q ≫ fst _ _) ≫ lift (𝟙 A.X) 1 by
      simp, Category.assoc, right,
    comp_one] at this
  exact this.trans (congrArg Over.Hom.left (comp_one (M := B.X) Q).symm)

variable {I : Type}

theorem aux_lem_83 (c : AuxNs6103 A.X I) (c' : AuxNs6103 B.X I)
    (h : ∀ (y : I → aux_sym_7787) (P : algHomDef_172 A), c.AuxNs2941 P.schemeRingHomDef y →
      ∃ Q : algHomDef_172 B, c'.AuxNs2941 Q.schemeRingHomDef y) :
    ∃ f : A.X ⟶ B.X, ∀ (y : I → aux_sym_7787) (P : algHomDef_172 A) (Q : algHomDef_172 B),
      c.AuxNs2941 P.schemeRingHomDef y → c'.AuxNs2941 Q.schemeRingHomDef y →
      P.aux_sym_4280 ≫ f = Q.aux_sym_4280 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  let d : AuxNs1505 A.X I := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  let d' : AuxNs1505 B.X I := ⟨c'.1, c'.2, c'.3, c'.4, c'.5, c'.6, c'.7, c'.8⟩
  choose x hx using fun P : algHomDef_172 A => d.aux_lem_29750 P.schemeRingHomDef
  choose φ hφ using fun P => h _ P (hx P)
  have key {P : algHomDef_172 A} {y} (k : d.AuxNs3792 P.schemeRingHomDef y) :
    d'.AuxNs3792 (φ P).schemeRingHomDef y :=
    (AuxNs1505.AuxNs3792.iff_of_scheme_lem_14 d' (hφ P)).2 ((AuxNs1505.AuxNs3792.iff_of_scheme_lem_14 d
      (hx P)).1 k)
  obtain ⟨f, hf⟩ :=
    aux_eq_lem_8893 (S := Set.univ) d' (Set.image_univ ▸ of_scheme_ring_hom_lem_5
    (algebraMap K aux_sym_7787) A.X)
    (fun P => (φ P.1).aux_sym_4280) fun P => (hx P.1).elim fun j k => ⟨_, c.ratio j, k.1, fun Q m =>
      key (P := Q.1) (by
      have one : auxDef_7241 Q.1.left _ (c.ratio j j) = (1 : aux_sym_7787) := by
        rw [c.aux_sym_6992]
        exact (aux_eq_lem_2311 m _).trans (map_one _)
      exact ⟨j, m, .of_mul_eq_one 1 ((_root_.mul_one _).trans one), fun i =>
        ((congrArg (· * _) one).trans (_root_.one_mul _)).symm⟩)⟩
  exact ⟨f, fun y P Q k k' => (hf ⟨P.aux_sym_4280, trivial⟩).trans (AuxNs1505.AuxNs3792.ext d'
    (key k) k')⟩

theorem aux_lem_10412 (c : AuxNs6103 A.X I) (c' : AuxNs6103 B.X I)
    (h : ∀ y : I → aux_sym_7787, (∃ P : algHomDef_172 A, c.AuxNs2941 P.schemeRingHomDef y) ↔
      ∃ Q : algHomDef_172 B, c'.AuxNs2941 Q.schemeRingHomDef y) {o : I → aux_sym_7787}
    (zero : c.AuxNs2941 (0 : algHomDef_172 A).schemeRingHomDef o) (zero' : c'.AuxNs2941
      (0 : algHomDef_172 B).schemeRingHomDef o) : AuxNs6453 A B := by
  obtain ⟨f, hf⟩ := aux_lem_83 c c' fun y P k => (h y).1 ⟨P, k⟩
  obtain ⟨g, hg⟩ := aux_lem_83 c' c fun y P k => (h y).2 ⟨P, k⟩
  have ext {T : Over (Spec (.of K))} [IsReduced T.left] [LocallyOfFiniteType T.hom]
    {C : SchemeStruct7 K} {u v : T ⟶ C.X}
      (k : ∀ P : schemeRingHomDef_29 (algebraMap K aux_sym_7787) ⟶ T, P ≫ u = P ≫ v) : u = v :=
    aux_eq_lem_5402 (S := Set.univ) (Set.image_univ ▸ of_scheme_ring_hom_lem_5
      (algebraMap K aux_sym_7787) T) fun P _ => k P
  have point {C : SchemeStruct7 K} (d : AuxNs6103 C.X I) (P : algHomDef_172 C) :
    ∃ y, d.AuxNs2941 P.schemeRingHomDef y :=
    AuxNs1505.aux_lem_29750 ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8⟩ P.schemeRingHomDef
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  have one : (1 : A.X ⟶ A.X) ≫ f = 1 := ext fun P => by
    rw [← Category.assoc, comp_one, comp_one]
    exact hf o 0 0 zero zero'
  have unit : η[A.X] ≫ f = 1 := by
    rw [← comp_one η[A.X], ← one, ← Category.assoc, comp_one, one_eq_one]
  have mul := aux_eq_lem_9797 (δ := (μ ≫ f) / (fst _ _ ≫ f * snd _ _ ≫ f))
    (by simp [GrpObj.comp_div, comp_mul, unit, leftUnitor_hom])
    (by simp [GrpObj.comp_div, comp_mul, one, ← Hom.mul_def, ← Category.assoc])
  refine ⟨⟨f, g, ext fun P => ?_, ext fun Q => ?_⟩,
    .mk' (fun P => Additive.ofMul (P.aux_sym_4280 ≫ f)) fun P Q => ?_,
    fun _ => rfl⟩
  · obtain ⟨y, k⟩ := point c P
    obtain ⟨Q, k'⟩ := (h y).1 ⟨P, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (hf y P Q k k')).trans
      (hg y Q P k' k))
  · obtain ⟨y, k⟩ := point c' Q
    obtain ⟨P, k'⟩ := (h y).2 ⟨Q, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (hg y Q P k k')).trans
      (hf y P Q k' k))
  change (P.aux_sym_4280 * Q.aux_sym_4280) ≫ f = P.aux_sym_4280 ≫ f * Q.aux_sym_4280 ≫ f
  rw [Hom.mul_def, Category.assoc, div_eq_one.1 mul, comp_mul, lift_fst_assoc, lift_snd_assoc]

end AuxNs4304

end
