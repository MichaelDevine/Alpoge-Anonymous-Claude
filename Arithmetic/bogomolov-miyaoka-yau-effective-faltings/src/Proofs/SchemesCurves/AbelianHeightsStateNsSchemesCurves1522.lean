import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



open CategoryTheory AlgebraicGeometry SchemesCurvesNs914
theorem schemes_curves_prop_lem_1522 {Φ : SchemesCurvesNs914} {E : Type} [Field E] (φ : Φ.CoreArithmeticNs1128 E) (P : Φ.ArtinGaloisNs1844)
    (hV : ⊤ ≤ φ.t ⁻¹ᵁ P.V) :
    IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    IsPushout (Φ.π.appLE P.V P.U P.le) (φ.t.appLE P.V ⊤ hV)
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl) (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top) := by
  have H := Scheme.Hom.isPullback_resLE φ.isPullback (US := P.V) (UT := ⊤) (UX := P.U) hV P.le
    (UY := φ.i ⁻¹ᵁ P.U) (by simp)
  have : IsAffine P.U := P.affine
  have : IsAffine P.V := P.val_fld_1762
  have : IsAffine (⊤ : (Spec (.of E)).Opens) := isAffineOpen_top _
  refine ⟨IsAffine.of_isPullback H, ?_⟩
  have : IsAffine (φ.i ⁻¹ᵁ P.U) := IsAffine.of_isPullback H
  refine (isPushout_appTop_of_isPullback H).of_iso P.V.topIso P.U.topIso
    (⊤ : (Spec (.of E)).Opens).topIso
    (φ.i ⁻¹ᵁ P.U).topIso ?_ ?_ ?_ ?_
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm

theorem schemes_curves_prop_of_scheme_lem_266 (Y : Scheme.{0}) [IsIntegral Y] (W : Y.Opens)
    (h : genericPoint Y ∈ W)
    (s : Γ(Y, W)) : IsSchemeExistsPred16 (schemeDef_124 Y) s (Y.presheaf.germ W (genericPoint Y) h s) := by
  have e : schemeDef_124 Y = Spec.map (𝟙 _) ≫ Y.fromSpecStalk (genericPoint Y) := by simp [schemeDef_124]
  unfold IsSchemeExistsPred16
  rw [e]
  have h' : (Spec.map (𝟙 (Y.presheaf.stalk (genericPoint Y))) ≫ Y.fromSpecStalk (genericPoint Y))
      (IsLocalRing.closedPoint _) ∈ W := by simpa using h
  refine ⟨h', ?_⟩
  have := ConcreteCategory.congr_hom
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk
      (𝟙 (Y.presheaf.stalk (genericPoint Y))) W h') s
  rw [CategoryTheory.comp_apply] at this
  exact this

theorem scheme_prop_lem_40 {T : Scheme.{0}} {L : Type} [Field L] (t : Spec (.of L) ⟶ T)
    (V : T.Opens) (hV : ⊤ ≤ t ⁻¹ᵁ V) (g : Γ(T, V)) :
    IsSchemeExistsPred16 t g ((Scheme.ΓSpecIso (.of L)).hom (t.appLE V ⊤ hV g)) := by
  have h : sum_eq_lem_44 t ∈ V := hV trivial
  refine ⟨h, ?_⟩
  have := ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo t V h) g
  rw [CategoryTheory.comp_apply] at this
  refine this.trans ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, Scheme.Hom.appLE, CategoryTheory.comp_apply]
  rfl

theorem scheme_eq_lem_348 {F : Type} [Field F] (C : SmoothCurve F) (W : C.X.Opens)
    (h : genericPoint C.X ∈ W) (s : Γ(Spec (.of F), ⊤)) :
    algebraMap F C.field ((Scheme.ΓSpecIso (.of F)).hom s) =
      C.X.presheaf.germ W _ h (C.hom.appLE ⊤ W le_top s) := by
  show SmoothCurve.constants_2 C.hom _ = _
  simp [SmoothCurve.constants_2, Scheme.Hom.appLE, Scheme.Hom.appTop]
  erw [TopCat.Presheaf.germ_res_apply]
  rfl

theorem schemes_curves_eq_of_scheme_lem_32 (Y : Scheme.{0}) [IsIntegral Y] :
    sum_eq_lem_44 (schemeDef_124 Y) = genericPoint Y :=
  Scheme.fromSpecStalk_closedPoint

theorem schemes_curves_eq_lem_3856 {Φ : SchemesCurvesNs914} {E : Type} [Field E] (φ : Φ.CoreArithmeticNs1128 E) :
    sum_eq_lem_44 φ.q = φ.i (genericPoint φ.C.X) := by
  show φ.i (sum_eq_lem_44 (schemeDef_124 φ.C.X)) = _
  rw [schemes_curves_eq_of_scheme_lem_32]

theorem schemes_curves_le_lem_184 {Φ : SchemesCurvesNs914} {E : Type} [Field E] (φ : Φ.CoreArithmeticNs1128 E) (P : Φ.ArtinGaloisNs1844)
    (h : sum_eq_lem_44 φ.q ∈ P.U) : ⊤ ≤ φ.t ⁻¹ᵁ P.V := by
  intro x _
  have hx : x = φ.C.hom (genericPoint φ.C.X) := Subsingleton.elim _ _
  have hw : Φ.π (φ.i (genericPoint φ.C.X)) = φ.t (φ.C.hom (genericPoint φ.C.X)) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, φ.isPullback.w]
  show φ.t x ∈ P.V
  rw [hx, ← hw]
  exact P.le (schemes_curves_eq_lem_3856 φ ▸ h)

theorem schemes_curves_prop_lem_776 (core_arithmetic_eq_lem_6184 : SchemesCurvesNs258) (val_fld_2664 : IsSchemeIffPred4) {Φ : SchemesCurvesNs914}
    {E : Type} [Field E] (φ : Φ.CoreArithmeticNs1128 E) (P : Φ.ArtinGaloisNs1844) (h : sum_eq_lem_44 φ.q ∈ P.U)
    (hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U) (b : P.B) :
    Value2 φ.q (P.ι b) (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) := by
  have hu : sum_eq_lem_44 (schemeDef_124 φ.C.X) ∈ φ.i ⁻¹ᵁ P.U := by
    rw [schemes_curves_eq_of_scheme_lem_32]; exact hg
  have hs := ((val_fld_2664 φ.C.X (φ.i ⁻¹ᵁ P.U) φ.C.field).1 (schemeDef_124 φ.C.X)).2.2 Φ.X φ.i P.U
    le_rfl b
    (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) hu
  exact ((core_arithmetic_eq_lem_6184 Φ.X φ.C.field φ.q).2.1 P.U P.mem b _ h).2
    (hs.1 (schemes_curves_prop_of_scheme_lem_266 _ _ hg _))

theorem schemes_curves_mem_lem_104 : IsCoreArithmeticEqPred2646 := by
  intro _ _ core_arithmetic_eq_lem_6184 val_fld_2664 _ _ Φ E _ _ φ P
  refine ⟨fun h => ?_, fun t ρ hr => ?_⟩
  · have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
      show φ.i _ ∈ P.U
      rw [← schemes_curves_eq_lem_3856]
      exact h
    have htop := schemes_curves_le_lem_184 φ P h
    refine ⟨(φ.t.appLE P.V ⊤ htop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom,
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl ≫ φ.C.X.presheaf.germ _ _ hg).hom, h, fun g => ?_,
      fun b => ?_⟩
    · exact scheme_prop_lem_40 φ.t P.V htop g
    · exact schemes_curves_prop_lem_776 core_arithmetic_eq_lem_6184 val_fld_2664 φ P h hg b
  obtain ⟨h, ht, hρ⟩ := hr
  have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
    show φ.i _ ∈ P.U
    rw [← schemes_curves_eq_lem_3856]
    exact h
  have htop := schemes_curves_le_lem_184 φ P h
  obtain ⟨h_step_hyp_45892, hpo⟩ := schemes_curves_prop_lem_1522 φ P htop
  let MatrixLinearNs556 := φ.C.X.presheaf.germ (φ.i ⁻¹ᵁ P.U) _ hg
  have IsCoreArithmeticLePred400 : ∀ b, ρ b = MatrixLinearNs556 (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b) := by
    intro b
    obtain ⟨⟨ψ, hψ, -⟩, -⟩ := core_arithmetic_eq_lem_6184 Φ.X φ.C.field φ.q
    obtain ⟨h1, e1⟩ := (hψ _ _).1 (hρ b)
    obtain ⟨h2, e2⟩ := (hψ _ _).1 (schemes_curves_prop_lem_776 core_arithmetic_eq_lem_6184 val_fld_2664 φ P h hg b)
    exact e1.symm.trans e2
  have coreArithmeticDef_2008 : ∀ g, t g = (Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop g) := by
    intro g
    obtain ⟨h1, e1⟩ := ht g
    obtain ⟨h2, e2⟩ := scheme_prop_lem_40 φ.t P.V htop g
    exact e1.symm.trans e2
  have polynomialRingsDef_1182 : ∀ c : E, algebraMap E φ.C.field c =
      MatrixLinearNs556 (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top ((Scheme.ΓSpecIso (.of E)).inv c)) := by
    intro c
    rw [← scheme_eq_lem_348 φ.C _ hg]
    simp
  have hw : ∀ a, φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl (Φ.π.appLE P.V P.U P.le a) =
      φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top (φ.t.appLE P.V ⊤ htop a) := by
    intro a
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, hpo.w]
  have h_step_hyp_5926 : ρ.comp (algebraMap P.A P.B) = (algebraMap E φ.C.field).comp t := by
    refine RingHom.ext fun a => ?_
    refine (IsCoreArithmeticLePred400 (Φ.π.appLE P.V P.U P.le a)).trans ((congrArg MatrixLinearNs556 (hw a)).trans ?_)
    show _ = algebraMap E φ.C.field (t a)
    rw [coreArithmeticDef_2008 a, polynomialRingsDef_1182]
    simp
  have hsub : ∀ x ∈ Algebra.adjoin E (Set.range ρ), x ∈ Set.range MatrixLinearNs556 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact ⟨_, (IsCoreArithmeticLePred400 b).symm⟩
    | algebraMap r => exact ⟨_, (polynomialRingsDef_1182 r).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ _ _⟩
  let h_step_hyp_62816 := Algebra.adjoin E (Set.range ρ)
  let polynomial_rings_eq_lem_418 : Γ(Φ.X, P.U) ⟶ CommRingCat.of h_step_hyp_62816 :=
    CommRingCat.ofHom (ρ.codRestrict h_step_hyp_62816 fun b => Algebra.subset_adjoin ⟨b, rfl⟩)
  let abs_exists_lem_12 : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of h_step_hyp_62816 :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E h_step_hyp_62816)
  have kw : Φ.π.appLE P.V P.U P.le ≫ polynomial_rings_eq_lem_418 = φ.t.appLE P.V ⊤ htop ≫ abs_exists_lem_12 := by
    ext a
    show ρ (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E φ.C.field ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun h_step_hyp_5926 a).trans (congrArg (algebraMap E φ.C.field) (coreArithmeticDef_2008 a))
  have zmodDef_48 : ∀ a, MatrixLinearNs556 a = ((hpo.desc polynomial_rings_eq_lem_418 abs_exists_lem_12 kw) a : h_step_hyp_62816) := by
    have : hpo.desc polynomial_rings_eq_lem_418 abs_exists_lem_12 kw ≫ CommRingCat.ofHom h_step_hyp_62816.val.toRingHom = MatrixLinearNs556 := by
      apply hpo.hom_ext
      · rw [hpo.inl_desc_assoc]
        ext b
        exact IsCoreArithmeticLePred400 b
      · rw [hpo.inr_desc_assoc]
        ext s
        exact scheme_eq_lem_348 φ.C _ hg s
    intro a
    rw [← this]
    rfl
  have h_step_hyp_7254 : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = submoduleDef_2 (φ.i ⁻¹ᵁ P.U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := hsub x hx
      exact ⟨hg, a, rfl⟩
    · rintro ⟨h', a, rfl⟩
      show MatrixLinearNs556 a ∈ _
      rw [zmodDef_48 a]
      exact ((hpo.desc polynomial_rings_eq_lem_418 abs_exists_lem_12 kw) a).2
  have h_step_hyp_25894 : IntermediateField.adjoin E (Set.range ρ) = ⊤ := by
    have : Nonempty (φ.i ⁻¹ᵁ P.U) := ⟨⟨_, hg⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen φ.C.X _ h_step_hyp_45892
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Γ(φ.C.X, φ.i ⁻¹ᵁ P.U)) x
    have mem : ∀ c : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U),
        algebraMap _ φ.C.field c ∈ IntermediateField.adjoin E (Set.range ρ) := by
      intro c
      apply IntermediateField.algebra_adjoin_le_adjoin
      show MatrixLinearNs556 c ∈ _
      rw [zmodDef_48 c]
      exact ((hpo.desc polynomial_rings_eq_lem_418 abs_exists_lem_12 kw) c).2
    exact div_mem (mem a) (mem b)
  refine ⟨⟨h_step_hyp_5926, h_step_hyp_25894⟩, h_step_hyp_45892, h_step_hyp_7254, fun R _ _ ν hν => ?_⟩
  let h_step_hyp_29124 : Γ(Φ.X, P.U) ⟶ CommRingCat.of R := CommRingCat.ofHom ν
  let h_step_hyp_37426 : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of R :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E R)
  have h_step_hyp_1480 : Φ.π.appLE P.V P.U P.le ≫ h_step_hyp_29124 = φ.t.appLE P.V ⊤ htop ≫ h_step_hyp_37426 := by
    ext a
    show ν (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E R ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun hν a).trans (congrArg (algebraMap E R) (coreArithmeticDef_2008 a))
  let d := hpo.desc h_step_hyp_29124 h_step_hyp_37426 h_step_hyp_1480
  have hinj : Function.Injective MatrixLinearNs556 := germ_injective_of_isIntegral _ _ hg
  let e : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U) ≃+* MatrixLinearNs556.hom.range := RingEquiv.ofBijective MatrixLinearNs556.hom.rangeRestrict
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), MatrixLinearNs556.hom.rangeRestrict_surjective⟩
  let incl : h_step_hyp_62816 →+* MatrixLinearNs556.hom.range :=
    h_step_hyp_62816.val.toRingHom.codRestrict _ fun w => RingHom.mem_range.2 (hsub w.1 w.2)
  let core_arithmetic_ne_zero_lem_264 : h_step_hyp_62816 →+* R := d.hom.comp (e.symm.toRingHom.comp incl)
  have he : ∀ a (w : h_step_hyp_62816), MatrixLinearNs556 a = w → e.symm (incl w) = a := by
    intro a w haw
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    exact haw.symm
  refine ⟨{ core_arithmetic_ne_zero_lem_264 with commutes' := fun c => ?_ }, fun a => ?_⟩
  · show d (e.symm (incl (algebraMap E h_step_hyp_62816 c))) = algebraMap E R c
    rw [he _ (algebraMap E h_step_hyp_62816 c) (polynomialRingsDef_1182 c).symm]
    have := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (.of E)).inv c)) (hpo.inr_desc h_step_hyp_29124 h_step_hyp_37426 h_step_hyp_1480)
    exact this.trans (by simp [h_step_hyp_37426])
  · show d (e.symm (incl ⟨ρ a, _⟩)) = ν a
    rw [he _ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ (IsCoreArithmeticLePred400 a).symm]
    have := congrArg (fun m => m.hom a) (hpo.inl_desc h_step_hyp_29124 h_step_hyp_37426 h_step_hyp_1480)
    exact this

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
