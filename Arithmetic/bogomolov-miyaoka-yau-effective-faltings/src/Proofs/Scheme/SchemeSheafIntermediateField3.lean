import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



open CategoryTheory AlgebraicGeometry AuxStruct314
theorem aux_lem_30300 {Φ : AuxStruct314} {E : Type} [Field E] (φ : Φ.aux_sym_2892 E) (P : Φ.AuxStruct203)
    (hV : ⊤ ≤ φ.t ⁻¹ᵁ P.V) :
    IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    IsPushout (Φ.π.appLE P.V P.U P.le) (φ.t.appLE P.V ⊤ hV)
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl) (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top) := by
  have H := Scheme.Hom.isPullback_resLE φ.isPullback (US := P.V) (UT := ⊤) (UX := P.U) hV P.le
    (UY := φ.i ⁻¹ᵁ P.U) (by simp)
  have : IsAffine P.U := P.affine
  have : IsAffine P.V := P.fld_774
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

theorem of_scheme_lem_153 (Y : Scheme.{0}) [IsIntegral Y] (W : Y.Opens)
    (h : genericPoint Y ∈ W)
    (s : Γ(Y, W)) : schemeDef_249 (schemeDef_143 Y) s (Y.presheaf.germ W (genericPoint Y) h s) := by
  have e : schemeDef_143 Y = Spec.map (𝟙 _) ≫ Y.fromSpecStalk (genericPoint Y) := by simp [schemeDef_143]
  unfold schemeDef_249
  rw [e]
  have h' : (Spec.map (𝟙 (Y.presheaf.stalk (genericPoint Y))) ≫ Y.fromSpecStalk (genericPoint Y))
      (IsLocalRing.closedPoint _) ∈ W := by simpa using h
  refine ⟨h', ?_⟩
  have := ConcreteCategory.congr_hom
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk
      (𝟙 (Y.presheaf.stalk (genericPoint Y))) W h') s
  rw [CategoryTheory.comp_apply] at this
  exact this

theorem scheme_lem_95 {T : Scheme.{0}} {L : Type} [Field L] (t : Spec (.of L) ⟶ T)
    (V : T.Opens) (hV : ⊤ ≤ t ⁻¹ᵁ V) (g : Γ(T, V)) :
    schemeDef_249 t g ((Scheme.ΓSpecIso (.of L)).hom (t.appLE V ⊤ hV g)) := by
  have h : aux_sym_234 t ∈ V := hV trivial
  refine ⟨h, ?_⟩
  have := ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo t V h) g
  rw [CategoryTheory.comp_apply] at this
  refine this.trans ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, Scheme.Hom.appLE, CategoryTheory.comp_apply]
  rfl

theorem scheme_alg_hom_lem_8 {F : Type} [Field F] (C : AuxNs2369 F) (W : C.X.Opens)
    (h : genericPoint C.X ∈ W) (s : Γ(Spec (.of F), ⊤)) :
    algebraMap F C.field ((Scheme.ΓSpecIso (.of F)).hom s) =
      C.X.presheaf.germ W _ h (C.hom.appLE ⊤ W le_top s) := by
  show AuxNs2369.aux_sym_391 C.hom _ = _
  simp [AuxNs2369.aux_sym_391, Scheme.Hom.appLE, Scheme.Hom.appTop]
  erw [TopCat.Presheaf.germ_res_apply]
  rfl

theorem eq_of_scheme_lem_19 (Y : Scheme.{0}) [IsIntegral Y] :
    aux_sym_234 (schemeDef_143 Y) = genericPoint Y :=
  Scheme.fromSpecStalk_closedPoint

theorem aux_eq_lem_15697 {Φ : AuxStruct314} {E : Type} [Field E] (φ : Φ.aux_sym_2892 E) :
    aux_sym_234 φ.q = φ.i (genericPoint φ.C.X) := by
  show φ.i (aux_sym_234 (schemeDef_143 φ.C.X)) = _
  rw [eq_of_scheme_lem_19]

theorem aux_le_lem_3969 {Φ : AuxStruct314} {E : Type} [Field E] (φ : Φ.aux_sym_2892 E) (P : Φ.AuxStruct203)
    (h : aux_sym_234 φ.q ∈ P.U) : ⊤ ≤ φ.t ⁻¹ᵁ P.V := by
  intro x _
  have hx : x = φ.C.hom (genericPoint φ.C.X) := Subsingleton.elim _ _
  have hw : Φ.π (φ.i (genericPoint φ.C.X)) = φ.t (φ.C.hom (genericPoint φ.C.X)) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, φ.isPullback.w]
  show φ.t x ∈ P.V
  rw [hx, ← hw]
  exact P.le (aux_eq_lem_15697 φ ▸ h)

theorem aux_lem_16075 (aux_sym_2805 : AuxNs1781) (aux_sym_4499 : auxDef_11446) {Φ : AuxStruct314}
    {E : Type} [Field E] (φ : Φ.aux_sym_2892 E) (P : Φ.AuxStruct203) (h : aux_sym_234 φ.q ∈ P.U)
    (hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U) (b : P.B) :
    algHomDef_4 φ.q (P.ι b) (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) := by
  have hu : aux_sym_234 (schemeDef_143 φ.C.X) ∈ φ.i ⁻¹ᵁ P.U := by
    rw [eq_of_scheme_lem_19]; exact hg
  have hs := ((aux_sym_4499 φ.C.X (φ.i ⁻¹ᵁ P.U) φ.C.field).1 (schemeDef_143 φ.C.X)).2.2 Φ.X φ.i P.U
    le_rfl b
    (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) hu
  exact ((aux_sym_2805 Φ.X φ.C.field φ.q).2.1 P.U P.mem b _ h).2
    (hs.1 (of_scheme_lem_153 _ _ hg _))

theorem aux_lem_6920 : auxDef_12357 := by
  intro _ _ aux_sym_2805 aux_sym_4499 _ _ Φ E _ _ φ P
  refine ⟨fun h => ?_, fun t ρ hr => ?_⟩
  · have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
      show φ.i _ ∈ P.U
      rw [← aux_eq_lem_15697]
      exact h
    have htop := aux_le_lem_3969 φ P h
    refine ⟨(φ.t.appLE P.V ⊤ htop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom,
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl ≫ φ.C.X.presheaf.germ _ _ hg).hom, h, fun g => ?_,
      fun b => ?_⟩
    · exact scheme_lem_95 φ.t P.V htop g
    · exact aux_lem_16075 aux_sym_2805 aux_sym_4499 φ P h hg b
  obtain ⟨h, ht, hρ⟩ := hr
  have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
    show φ.i _ ∈ P.U
    rw [← aux_eq_lem_15697]
    exact h
  have htop := aux_le_lem_3969 φ P h
  obtain ⟨h_step_40528, hpo⟩ := aux_lem_30300 φ P htop
  let aux_sym_1905 := φ.C.X.presheaf.germ (φ.i ⁻¹ᵁ P.U) _ hg
  have aux_sym_8671 : ∀ b, ρ b = aux_sym_1905 (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b) := by
    intro b
    obtain ⟨⟨ψ, hψ, -⟩, -⟩ := aux_sym_2805 Φ.X φ.C.field φ.q
    obtain ⟨h1, e1⟩ := (hψ _ _).1 (hρ b)
    obtain ⟨h2, e2⟩ := (hψ _ _).1 (aux_lem_16075 aux_sym_2805 aux_sym_4499 φ P h hg b)
    exact e1.symm.trans e2
  have aux_sym_7506 : ∀ g, t g = (Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop g) := by
    intro g
    obtain ⟨h1, e1⟩ := ht g
    obtain ⟨h2, e2⟩ := scheme_lem_95 φ.t P.V htop g
    exact e1.symm.trans e2
  have aux_sym_10340 : ∀ c : E, algebraMap E φ.C.field c =
      aux_sym_1905 (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top ((Scheme.ΓSpecIso (.of E)).inv c)) := by
    intro c
    rw [← scheme_alg_hom_lem_8 φ.C _ hg]
    simp
  have hw : ∀ a, φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl (Φ.π.appLE P.V P.U P.le a) =
      φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top (φ.t.appLE P.V ⊤ htop a) := by
    intro a
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, hpo.w]
  have h_step_5188 : ρ.comp (algebraMap P.A P.B) = (algebraMap E φ.C.field).comp t := by
    refine RingHom.ext fun a => ?_
    refine (aux_sym_8671 (Φ.π.appLE P.V P.U P.le a)).trans ((congrArg aux_sym_1905 (hw a)).trans ?_)
    show _ = algebraMap E φ.C.field (t a)
    rw [aux_sym_7506 a, aux_sym_10340]
    simp
  have hsub : ∀ x ∈ Algebra.adjoin E (Set.range ρ), x ∈ Set.range aux_sym_1905 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact ⟨_, (aux_sym_8671 b).symm⟩
    | algebraMap r => exact ⟨_, (aux_sym_10340 r).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ _ _⟩
  let h_step_55606 := Algebra.adjoin E (Set.range ρ)
  let aux_sym_878 : Γ(Φ.X, P.U) ⟶ CommRingCat.of h_step_55606 :=
    CommRingCat.ofHom (ρ.codRestrict h_step_55606 fun b => Algebra.subset_adjoin ⟨b, rfl⟩)
  let aux_sym_549 : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of h_step_55606 :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E h_step_55606)
  have kw : Φ.π.appLE P.V P.U P.le ≫ aux_sym_878 = φ.t.appLE P.V ⊤ htop ≫ aux_sym_549 := by
    ext a
    show ρ (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E φ.C.field ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun h_step_5188 a).trans (congrArg (algebraMap E φ.C.field) (aux_sym_7506 a))
  have aux_sym_1515 : ∀ a, aux_sym_1905 a = ((hpo.desc aux_sym_878 aux_sym_549 kw) a : h_step_55606) := by
    have : hpo.desc aux_sym_878 aux_sym_549 kw ≫ CommRingCat.ofHom h_step_55606.val.toRingHom = aux_sym_1905 := by
      apply hpo.hom_ext
      · rw [hpo.inl_desc_assoc]
        ext b
        exact aux_sym_8671 b
      · rw [hpo.inr_desc_assoc]
        ext s
        exact scheme_alg_hom_lem_8 φ.C _ hg s
    intro a
    rw [← this]
    rfl
  have h_step_6366 : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = aux_decl_58 (φ.i ⁻¹ᵁ P.U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := hsub x hx
      exact ⟨hg, a, rfl⟩
    · rintro ⟨h', a, rfl⟩
      show aux_sym_1905 a ∈ _
      rw [aux_sym_1515 a]
      exact ((hpo.desc aux_sym_878 aux_sym_549 kw) a).2
  have h_step_22890 : IntermediateField.adjoin E (Set.range ρ) = ⊤ := by
    have : Nonempty (φ.i ⁻¹ᵁ P.U) := ⟨⟨_, hg⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen φ.C.X _ h_step_40528
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Γ(φ.C.X, φ.i ⁻¹ᵁ P.U)) x
    have mem : ∀ c : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U),
        algebraMap _ φ.C.field c ∈ IntermediateField.adjoin E (Set.range ρ) := by
      intro c
      apply IntermediateField.algebra_adjoin_le_adjoin
      show aux_sym_1905 c ∈ _
      rw [aux_sym_1515 c]
      exact ((hpo.desc aux_sym_878 aux_sym_549 kw) c).2
    exact div_mem (mem a) (mem b)
  refine ⟨⟨h_step_5188, h_step_22890⟩, h_step_40528, h_step_6366, fun R _ _ ν hν => ?_⟩
  let h_step_25740 : Γ(Φ.X, P.U) ⟶ CommRingCat.of R := CommRingCat.ofHom ν
  let h_step_33041 : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of R :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E R)
  have h_step_1259 : Φ.π.appLE P.V P.U P.le ≫ h_step_25740 = φ.t.appLE P.V ⊤ htop ≫ h_step_33041 := by
    ext a
    show ν (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E R ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun hν a).trans (congrArg (algebraMap E R) (aux_sym_7506 a))
  let d := hpo.desc h_step_25740 h_step_33041 h_step_1259
  have hinj : Function.Injective aux_sym_1905 := germ_injective_of_isIntegral _ _ hg
  let e : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U) ≃+* aux_sym_1905.hom.range := RingEquiv.ofBijective aux_sym_1905.hom.rangeRestrict
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), aux_sym_1905.hom.rangeRestrict_surjective⟩
  let incl : h_step_55606 →+* aux_sym_1905.hom.range :=
    h_step_55606.val.toRingHom.codRestrict _ fun w => RingHom.mem_range.2 (hsub w.1 w.2)
  let aux_sym_3731 : h_step_55606 →+* R := d.hom.comp (e.symm.toRingHom.comp incl)
  have he : ∀ a (w : h_step_55606), aux_sym_1905 a = w → e.symm (incl w) = a := by
    intro a w haw
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    exact haw.symm
  refine ⟨{ aux_sym_3731 with commutes' := fun c => ?_ }, fun a => ?_⟩
  · show d (e.symm (incl (algebraMap E h_step_55606 c))) = algebraMap E R c
    rw [he _ (algebraMap E h_step_55606 c) (aux_sym_10340 c).symm]
    have := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (.of E)).inv c)) (hpo.inr_desc h_step_25740 h_step_33041 h_step_1259)
    exact this.trans (by simp [h_step_33041])
  · show d (e.symm (incl ⟨ρ a, _⟩)) = ν a
    rw [he _ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ (aux_sym_8671 a).symm]
    have := congrArg (fun m => m.hom a) (hpo.inl_desc h_step_25740 h_step_33041 h_step_1259)
    exact this

end aux_sym_5167.AuxNs2369.AuxNs409
