import Proofs.Scheme.SchemeNumberFieldMvpolyDefs
import Proofs.NumberField.NumberFieldFinrankComputable
import Proofs.Scheme.SchemeMvpolyRingHom2

namespace AuxNs4304

open SchemeGaloisNs AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

private theorem eq_of_scheme_lem_60 {Y Z : Scheme.{0}} [IsIntegral Y] (y : Y ⟶ Spec (.of aux_sym_4014)) [UniversallyClosed y]
    {W : Z.Opens} (hW : IsAffineOpen W) {g : Y ⟶ Z} (hg : Set.range g ⊆ W) {s s' : Spec (.of aux_sym_4014) ⟶ Y}
    (hs : s ≫ y = 𝟙 _) (hs' : s' ≫ y = 𝟙 _) : s ≫ g = s' ≫ g := by
  have : IsAffine W := hW
  have aux_sym_1139 := (IsAlgClosed.ringHom_bijective_of_isIntegral _ (RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _ (Scheme.ΓSpecIso (.of aux_sym_4014)).symm.commRingCatIsoToRingEquiv.surjective)
    (isIntegral_appTop_of_universallyClosed y))).2
  have : Epi y.appTop := ConcreteCategory.epi_of_surjective _ (Function.Surjective.of_comp aux_sym_1139)
  rw [← IsOpenImmersion.lift_fac W.ι g (by rwa [W.range_ι]), ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ W.ι) (ext_of_isAffine ?_)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, (cancel_epi y.appTop).1 (show _ ≫ s.appTop = _ ≫ s'.appTop by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hs, hs'])]

variable {K : AuxStruct297} {A B : AuxNs4256 K}

theorem aux_eq_lem_9797 {δ : A.X ⊗ A.X ⟶ B.X} (left : η ▷ A.X ≫ δ = 1) (right : lift (𝟙 _) 1 ≫ δ = 1) : δ = 1 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have : UniversallyClosed (fst A.X A.X).left := inferInstanceAs (UniversallyClosed (pullback.fst A.X.hom A.X.hom))
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨_, ⟨W, hW, rfl⟩, mem, -⟩ := B.X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (η[B.X].left o)) isOpen_univ
  let V : A.X.left.Opens := ⟨_, ((fst A.X A.X).left.isClosedMap _ (δ.left ⁻¹ᵁ W).isOpen.isClosed_compl).isOpen_compl⟩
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
  refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated B.X.hom base ((fst A.X A.X).left ⁻¹ᵁ V).ι
    (aux_sym_1701.aux_sym_328.ext' (aux_sym_1701.aux_decl_413 (algebraMap K aux_sym_4014) (A.X ⊗ A.X)) (Scheme.Opens.ι _) B.X.hom
      (by rw [Category.assoc, Category.assoc, base]) fun q ⟨Q, hQ⟩ => ?_))
  replace hQ : Q.left = q ≫ _ := hQ
  rw [← Category.assoc, ← Category.assoc, ← hQ]
  have : IsIntegral (spec (algebraMap K aux_sym_4014) ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (pullback (X := Spec (.of aux_sym_4014)) (schemeRingHomDef_27 (algebraMap K aux_sym_4014)) A.X.hom))
  have : UniversallyClosed (fst (spec (algebraMap K aux_sym_4014)) A.X).left :=
    inferInstanceAs (UniversallyClosed (pullback.fst _ A.X.hom))
  have := eq_of_scheme_lem_60 (fst (spec (algebraMap K aux_sym_4014)) A.X).left hW
    (g := ((Q ≫ fst _ _) ▷ A.X ≫ δ).left) (by
      rintro _ ⟨z, rfl⟩
      refine by_contra fun hz => (q ((fst _ A.X).left z)).2 ⟨((Q ≫ fst _ _) ▷ A.X).left z, hz, ?_⟩
      exact (congrArg (·.left z) (whiskerRight_fst (Q ≫ fst A.X A.X) A.X)).trans
        (congrArg (fun f : Spec (.of aux_sym_4014) ⟶ _ =>
          (fst A.X A.X).left (f ((fst (spec (algebraMap K aux_sym_4014)) A.X).left z))) hQ))
    (congrArg Over.Hom.left (lift_fst (𝟙 _) (Q ≫ snd A.X A.X))) (congrArg Over.Hom.left (lift_fst (𝟙 _) (1 : _ ⟶ A.X)))
  rw [← Over.comp_left, ← Over.comp_left, lift_whiskerRight_assoc, lift_whiskerRight_assoc, Category.id_comp,
    lift_comp_fst_snd, show lift (Q ≫ fst _ _) 1 = (Q ≫ fst _ _) ≫ lift (𝟙 A.X) 1 by simp, Category.assoc, right,
    comp_one] at this
  exact this.trans (congrArg Over.Hom.left (comp_one (M := B.X) Q).symm)

variable {I : Type}

private theorem aux_lem_83 (c : AuxNs6103 A.X I) (c' : AuxNs6103 B.X I)
    (h : ∀ (y : I → aux_sym_4014) (P : AuxStruct92 A), c.AuxNs2941 P.aux_decl_92 y → ∃ Q : AuxStruct92 B, c'.AuxNs2941 Q.aux_decl_92 y) :
    ∃ f : A.X ⟶ B.X, ∀ (y : I → aux_sym_4014) (P : AuxStruct92 A) (Q : AuxStruct92 B), c.AuxNs2941 P.aux_decl_92 y → c'.AuxNs2941 Q.aux_decl_92 y →
      P.hom ≫ f = Q.hom := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  let d : aux_sym_1701.AuxStruct9 A.X I := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  let d' : aux_sym_1701.AuxStruct9 B.X I := ⟨c'.1, c'.2, c'.3, c'.4, c'.5, c'.6, c'.7, c'.8⟩
  choose x hx using fun P : AuxStruct92 A => d.aux_sym_4273 P.aux_decl_92
  choose φ hφ using fun P => h _ P (hx P)
  have key {P : AuxStruct92 A} {y} (k : d.aux_sym_6738 P.aux_decl_92 y) : d'.aux_sym_6738 (φ P).aux_decl_92 y :=
    (aux_sym_1701.AuxStruct9.aux_sym_6738.smul d' (hφ P)).2 ((aux_sym_1701.AuxStruct9.aux_sym_6738.smul d (hx P)).1 k)
  obtain ⟨f, hf⟩ := aux_sym_1701.aux_lem_83 (S := Set.univ) d' (Set.image_univ ▸ aux_sym_1701.aux_decl_413 (algebraMap K aux_sym_4014) A.X)
    (fun P => (φ P.1).hom) fun P => (hx P.1).elim fun j k => ⟨_, c.ratio j, k.1, fun Q m => key (P := Q.1) (by
      have one : ev Q.1.left _ (c.ratio j j) = (1 : aux_sym_4014) := by
        rw [c.aux_sym_6992]
        exact (aux_sym_1701.aux_sym_328.aux_sym_4299 m _).trans (map_one _)
      exact ⟨j, m, .of_mul_eq_one 1 ((_root_.mul_one _).trans one), fun i =>
        ((congrArg (· * _) one).trans (_root_.one_mul _)).symm⟩)⟩
  exact ⟨f, fun y P Q k k' => (hf ⟨P.hom, trivial⟩).trans (aux_sym_1701.AuxStruct9.aux_sym_6738.ext d' (key k) k')⟩

theorem aux_lem_10412 (c : AuxNs6103 A.X I) (c' : AuxNs6103 B.X I)
    (h : ∀ y : I → aux_sym_4014, (∃ P : AuxStruct92 A, c.AuxNs2941 P.aux_decl_92 y) ↔ ∃ Q : AuxStruct92 B, c'.AuxNs2941 Q.aux_decl_92 y) {o : I → aux_sym_4014}
    (zero : c.AuxNs2941 (0 : AuxStruct92 A).aux_decl_92 o) (zero' : c'.AuxNs2941 (0 : AuxStruct92 B).aux_decl_92 o) : AuxNs6453 A B := by
  obtain ⟨f, hf⟩ := aux_lem_83 c c' fun y P k => (h y).1 ⟨P, k⟩
  obtain ⟨g, hg⟩ := aux_lem_83 c' c fun y P k => (h y).2 ⟨P, k⟩
  have ext {T : Over (Spec (.of K))} [IsReduced T.left] [LocallyOfFiniteType T.hom] {C : AuxNs4256 K} {u v : T ⟶ C.X}
      (k : ∀ P : spec (algebraMap K aux_sym_4014) ⟶ T, P ≫ u = P ≫ v) : u = v :=
    aux_sym_1701.aux_eq_lem_244 (S := Set.univ) (Set.image_univ ▸ aux_sym_1701.aux_decl_413 (algebraMap K aux_sym_4014) T) fun P _ => k P
  have point {C : AuxNs4256 K} (d : AuxNs6103 C.X I) (P : AuxStruct92 C) : ∃ y, d.AuxNs2941 P.aux_decl_92 y :=
    aux_sym_1701.AuxStruct9.aux_sym_4273 ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8⟩ P.aux_decl_92
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  have one : (1 : A.X ⟶ A.X) ≫ f = 1 := ext fun P => by
    rw [← Category.assoc, comp_one, comp_one]
    exact hf o 0 0 zero zero'
  have unit : η[A.X] ≫ f = 1 := by rw [← comp_one η[A.X], ← one, ← Category.assoc, comp_one, one_eq_one]
  have mul := aux_eq_lem_9797 (δ := (μ ≫ f) / (fst _ _ ≫ f * snd _ _ ≫ f))
    (by simp [GrpObj.comp_div, comp_mul, unit, leftUnitor_hom])
    (by simp [GrpObj.comp_div, comp_mul, one, ← Hom.mul_def, ← Category.assoc])
  refine ⟨⟨f, g, ext fun P => ?_, ext fun Q => ?_⟩, .mk' (fun P => Additive.ofMul (P.hom ≫ f)) fun P Q => ?_,
    fun _ => rfl⟩
  · obtain ⟨y, k⟩ := point c P
    obtain ⟨Q, k'⟩ := (h y).1 ⟨P, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (hf y P Q k k')).trans (hg y Q P k' k))
  · obtain ⟨y, k⟩ := point c' Q
    obtain ⟨P, k'⟩ := (h y).2 ⟨Q, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (hg y Q P k k')).trans (hf y P Q k' k))
  change (P.hom * Q.hom) ≫ f = P.hom ≫ f * Q.hom ≫ f
  rw [Hom.mul_def, Category.assoc, div_eq_one.1 mul, comp_mul, lift_fst_assoc, lift_snd_assoc]

end AuxNs4304
