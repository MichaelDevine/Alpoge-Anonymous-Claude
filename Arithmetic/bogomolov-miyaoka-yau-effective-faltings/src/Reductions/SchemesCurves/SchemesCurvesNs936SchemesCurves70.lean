import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs16IdealSubmoduleMem
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936DataSchemesCurvesNs506
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

variable {A B C : Scheme.{u}}

def schemesCurvesDef_70 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) : B.Opens :=
  ⟨Set.range ⇑(W.ι ≫ γ).base, by
    have := h
    exact IsOpenImmersion.isOpen_range _⟩

theorem scheme_eq_lem_330 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (b : ↥B) : b ∈ schemesCurvesDef_70 γ W h ↔ ∃ w : W.toScheme, (W.ι ≫ γ).base w = b :=
  Iff.rfl

theorem schemes_curves_eq_lem_3814 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    Set.range ⇑(W.ι ≫ γ).base = Set.range ⇑(schemesCurvesDef_70 γ W h).ι.base :=
  (Scheme.Opens.range_ι (schemesCurvesDef_70 γ W h)).symm

noncomputable def schemeDef_276 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    W.toScheme ≅ (schemesCurvesDef_70 γ W h).toScheme :=
  letI : IsOpenImmersion (W.ι ≫ γ) := h
  IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (schemesCurvesDef_70 γ W h).ι (schemes_curves_eq_lem_3814 γ W h)

theorem schemes_curves_eq_lem_118 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (schemeDef_276 γ W h).hom ≫ (schemesCurvesDef_70 γ W h).ι = W.ι ≫ γ := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  have hsub : Set.range ⇑(W.ι ≫ γ).base ⊆ Set.range ⇑(schemesCurvesDef_70 γ W h).ι.base := by
    intro x hx
    rw [← schemes_curves_eq_lem_3814 γ W h]
    exact hx
  exact IsOpenImmersion.lift_fac (schemesCurvesDef_70 γ W h).ι (W.ι ≫ γ) hsub

theorem schemes_curves_eq_lem_4008 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (schemeDef_276 γ W h).inv ≫ W.ι ≫ γ = (schemesCurvesDef_70 γ W h).ι := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  show (IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (schemesCurvesDef_70 γ W h).ι
      (schemes_curves_eq_lem_3814 γ W h)).inv ≫ W.ι ≫ γ = (schemesCurvesDef_70 γ W h).ι
  simp

theorem schemes_curves_eq_lem_982 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (schemeDef_276 γ W h).hom ≫ (schemesCurvesDef_70 γ W h).ι ≫ f = W.ι ≫ γ ≫ f := by
  rw [← Category.assoc, schemes_curves_eq_lem_118, Category.assoc]

theorem schemes_curves_eq_lem_1280 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (schemeDef_276 γ W h).inv ≫ W.ι ≫ γ ≫ f = (schemesCurvesDef_70 γ W h).ι ≫ f := by
  have key : (schemeDef_276 γ W h).inv ≫ W.ι ≫ γ = (schemesCurvesDef_70 γ W h).ι := by
    rw [← schemes_curves_eq_lem_118 γ W h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h_eq_hyp_7968 : (schemeDef_276 γ W h).inv ≫ W.ι ≫ γ ≫ f
      = ((schemeDef_276 γ W h).inv ≫ W.ι ≫ γ) ≫ f := by
    simp only [Category.assoc]
  rw [h_eq_hyp_7968, key]

theorem schemes_curves_prop_lem_720 (γ : A ⟶ B) [IsOpenImmersion γ] :
    SchemesCurvesNs308.SchemesCurvesNs964 γ := by
  intro x
  refine ⟨⊤, ?_, ?_⟩
  · trivial
  · infer_instance

theorem schemes_curves_prop_of_scheme_lem_816 {A' : Scheme.{u}} (e : A' ≅ A) (γ : A ⟶ B)
    (h : SchemesCurvesNs308.SchemesCurvesNs964 γ) :
    SchemesCurvesNs308.SchemesCurvesNs964 (e.hom ≫ γ) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := h (e.hom.base x)
  have h_step_hyp_24086 : IsOpenImmersion (U.ι ≫ γ) := hU
  have h_step_hyp_40996 : IsOpenImmersion (U.ι ≫ e.inv) := inferInstance
  refine ⟨schemesCurvesDef_70 e.inv U h_step_hyp_40996, ?_, ?_⟩
  · have hmem : e.hom.base x ∈ Set.range ⇑U.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hxU
    obtain ⟨u, hu⟩ := hmem
    refine (scheme_eq_lem_330 e.inv U h_step_hyp_40996 x).mpr ⟨u, ?_⟩
    have hc : (U.ι ≫ e.inv).base u = e.inv.base (U.ι.base u) := by simp
    have h1 : (e.hom ≫ e.inv).base x = e.inv.base (e.hom.base x) := by simp
    have h2 : (𝟙 A' : A' ⟶ A').base x = x := by simp
    have h0 : (e.hom ≫ e.inv).base x = (𝟙 A' : A' ⟶ A').base x := by rw [e.hom_inv_id]
    rw [hc, hu, ← h1, h0, h2]
  · have h_eq_hyp_322 : (schemesCurvesDef_70 e.inv U h_step_hyp_40996).ι ≫ e.hom ≫ γ
        = (schemeDef_276 e.inv U h_step_hyp_40996).inv ≫ U.ι ≫ γ := by
      rw [← schemes_curves_eq_lem_4008 e.inv U h_step_hyp_40996]
      simp
    rw [h_eq_hyp_322]
    have : IsOpenImmersion (schemeDef_276 e.inv U h_step_hyp_40996).inv := inferInstance
    infer_instance

theorem schemes_curves_exists_of_surj_lem_4 (γ : A ⟶ B)
    (hγ : SchemesCurvesNs308.SchemesCurvesNs964 γ) [AlgebraicGeometry.Surjective γ]
    (b : ↥B) :
    ∃ (U : A.Opens) (hU : IsOpenImmersion (U.ι ≫ γ)), b ∈ schemesCurvesDef_70 γ U hU := by
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) b
  obtain ⟨U, haU, hU⟩ := hγ a
  have hmem : a ∈ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact haU
  obtain ⟨w, hw⟩ := hmem
  refine ⟨U, hU, (scheme_eq_lem_330 γ U hU b).mpr ⟨w, ?_⟩⟩
  have h1 : (U.ι ≫ γ).base w = γ.base (U.ι.base w) := by simp
  rw [h1, hw, ha]

private theorem schemes_curves_le_of_ideal_lem_40 {R S : Type u} [CommRing R] [CommRing S]
    (ψ : R →+* S) (ψ' : S →+* R) (hinv : ∀ x, ψ' (ψ x) = x) {A C : Ideal R}
    (hle : A.map ψ ≤ C.map ψ) : A ≤ C := by
  intro a ha
  have h1 : ψ a ∈ C.map ψ := hle (Ideal.mem_map_of_mem ψ ha)
  have h2 : ψ' (ψ a) ∈ (C.map ψ).map ψ' := Ideal.mem_map_of_mem ψ' h1
  rw [hinv a, Ideal.map_map] at h2
  have h3 : ψ'.comp ψ = RingHom.id R := RingHom.ext hinv
  rw [h3, Ideal.map_id] at h2
  exact h2

private theorem ideal_eq_of_scheme_lem_104 {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (S : Set Γ(X, V))
    (hcov : ∀ x : ↥X, x ∈ V → ∃ f ∈ S, x ∈ X.basicOpen f) :
    Ideal.span S = ⊤ := by
  rw [← hV.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, V))) ?_
  intro x hx
  obtain ⟨f, artin_galois_exists_lem_314, hxf⟩ := hcov x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, artin_galois_exists_lem_314⟩, hxf⟩

private theorem schemes_curves_le_of_ideal_scheme_lem_20 {X : Scheme.{u}} {I J : X.IdealSheafData}
    {V W : X.Opens} (hVW : V ≤ W) (hIJ : I.comap W.ι ≤ J.comap W.ι) :
    I.comap V.ι ≤ J.comap V.ι := by
  have hsub : Set.range ⇑V.ι.base ⊆ Set.range ⇑W.ι.base := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact hVW
  have hfac : IsOpenImmersion.lift W.ι V.ι hsub ≫ W.ι = V.ι :=
    IsOpenImmersion.lift_fac W.ι V.ι hsub
  have h1 : (I.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = I.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  have h2 : (J.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = J.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  rw [← h1, ← h2]
  exact Scheme.IdealSheafData.comap_mono _ hIJ

private theorem schemes_curves_le_of_ideal_scheme_lem_72 {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.affineOpens)
    (hc : I.comap (V : X.Opens).ι ≤ J.comap (V : X.Opens).ι) :
    I.ideal V ≤ J.ideal V := by
  have : IsAffine (V : X.Opens).toScheme := V.2
  have h_step_hyp_49488 : IsAffineOpen ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) := by
    rw [Scheme.Opens.ι_image_top]
    exact V.2
  have e : (⊤ : (V : X.Opens).toScheme.Opens)
      ≤ (V : X.Opens).ι ⁻¹ᵁ ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) :=
    fun x hx => ⟨x, hx, rfl⟩
  have hV : V = (⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), h_step_hyp_49488⟩ : X.affineOpens) :=
    Subtype.ext (Scheme.Opens.ι_image_top _).symm
  have hI := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), h_step_hyp_49488⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have matrix_eq_zero_lem_168 := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 J (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), h_step_hyp_49488⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have hle : (I.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
      ≤ (J.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ :=
    hc ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
  rw [hI, matrix_eq_zero_lem_168] at hle
  have happ : ((V : X.Opens).ι).appLE
        ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens))
        (⊤ : (V : X.Opens).toScheme.Opens) e
      = (((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom :=
    (Scheme.Hom.appIso_hom' _ _).symm
  rw [happ] at hle
  rw [hV]
  refine schemes_curves_le_of_ideal_lem_40 _
    ((((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv.hom) ?_ hle
  intro x
  have hxx : ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv = 𝟙 _ :=
    Iso.hom_inv_id _
  have h2 : (((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv).hom x = x := by
    rw [hxx]; simp
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

private theorem schemes_curves_mem_of_ideal_scheme_lem_14 {X : Scheme.{u}} (V : X.affineOpens)
    (C : Ideal Γ(X, (V : X.Opens))) (f a : Γ(X, (V : X.Opens)))
    (hmem : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom a ∈
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom C) :
    ∃ n : ℕ, f ^ n • a ∈ C := by
  have : IsLocalization.Away f Γ(X, X.basicOpen f) := V.2.isLocalization_basicOpen f
  have halg : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f))
      = (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom := rfl
  rw [← halg] at hmem
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f)] at hmem
  obtain ⟨⟨⟨c, hc⟩, ⟨m, hm⟩⟩, heq⟩ := hmem
  obtain ⟨k, hk⟩ := hm
  have hk' : f ^ k = m := hk
  have heq' : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) (a * m)
      = (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) c := by
    simpa using heq
  obtain ⟨d, hd⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(X, X.basicOpen f)).mp heq'
  obtain ⟨j, hj⟩ := d.2
  have hj' : f ^ j = (d : Γ(X, (V : X.Opens))) := hj
  refine ⟨j + k, ?_⟩
  have hmul : f ^ (j + k) * a = (d : Γ(X, (V : X.Opens))) * c := by
    rw [pow_add, hj', hk', mul_assoc, mul_comm m a]
    exact hd
  rw [smul_eq_mul, hmul]
  exact Ideal.mul_mem_left _ _ hc

theorem schemes_curves_le_of_ideal_lem {ι : Type v} (U : ι → B.Opens)
    (hU : ∀ b : ↥B, ∃ i, b ∈ U i) (J K : B.IdealSheafData)
    (h : ∀ i, J.comap (U i).ι ≤ K.comap (U i).ι) : J ≤ K := by
  show ∀ V : B.affineOpens, J.ideal V ≤ K.ideal V
  intro V a ha
  have h_step_hyp_28078 : IsAffineOpen (V : B.Opens) := V.2
  have h_mem_hyp_2074 : Ideal.span {f : Γ(B, (V : B.Opens)) | ∃ i, B.basicOpen f ≤ U i} = ⊤ := by
    refine ideal_eq_of_scheme_lem_104 h_step_hyp_28078 _ ?_
    intro x hx
    obtain ⟨i, hi⟩ := hU x
    obtain ⟨f, h_val_hyp_300, hxf⟩ :=
      AlgebraicGeometry.IsAffineOpen.exists_basicOpen_le h_step_hyp_28078 (⟨x, hi⟩ : ↥(U i)) hx
    exact ⟨f, ⟨i, h_val_hyp_300⟩, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (K.ideal V) _ h_mem_hyp_2074 a ?_
  rintro ⟨f, i, h_val_hyp_300⟩
  have hcomap : J.comap (B.basicOpen f).ι ≤ K.comap (B.basicOpen f).ι :=
    schemes_curves_le_of_ideal_scheme_lem_20 h_val_hyp_300 (h i)
  have h_ideal_norm_ideal_le_hyp_10 : J.ideal (B.affineBasicOpen f) ≤ K.ideal (B.affineBasicOpen f) :=
    schemes_curves_le_of_ideal_scheme_lem_72 (B.affineBasicOpen f) hcomap
  have ha' : (B.presheaf.map (homOfLE (B.basicOpen_le f)).op).hom a
      ∈ J.ideal (B.affineBasicOpen f) := by
    rw [← J.map_ideal_basicOpen V f]
    exact Ideal.mem_map_of_mem _ ha
  have ha'' := h_ideal_norm_ideal_le_hyp_10 ha'
  rw [← K.map_ideal_basicOpen V f] at ha''
  exact schemes_curves_mem_of_ideal_scheme_lem_14 V (K.ideal V) f a ha''

private theorem schemes_curves_eq_of_ideal_scheme_lem_676 {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem schemes_curves_le_of_ideal_surj_lem (γ : A ⟶ B)
    (hγ : SchemesCurvesNs308.SchemesCurvesNs964 γ) [AlgebraicGeometry.Surjective γ]
    (J K : B.IdealSheafData) (h : J.comap γ ≤ K.comap γ) : J ≤ K := by
  refine schemes_curves_le_of_ideal_lem
    (fun p : { U : A.Opens // IsOpenImmersion (U.ι ≫ γ) } => schemesCurvesDef_70 γ p.1 p.2) ?_ J K ?_
  · intro b
    obtain ⟨U, hU, hb⟩ := schemes_curves_exists_of_surj_lem_4 γ hγ b
    exact ⟨⟨U, hU⟩, hb⟩
  · rintro ⟨W, hW⟩
    show J.comap (schemesCurvesDef_70 γ W hW).ι ≤ K.comap (schemesCurvesDef_70 γ W hW).ι
    have key : ∀ L : B.IdealSheafData,
        (L.comap (schemesCurvesDef_70 γ W hW).ι).comap (schemeDef_276 γ W hW).hom
          = (L.comap γ).comap W.ι := by
      intro L
      rw [← Scheme.IdealSheafData.comap_comp, schemes_curves_eq_lem_118,
        ← Scheme.IdealSheafData.comap_comp]
    have h1 : (J.comap (schemesCurvesDef_70 γ W hW).ι).comap (schemeDef_276 γ W hW).hom
        ≤ (K.comap (schemesCurvesDef_70 γ W hW).ι).comap (schemeDef_276 γ W hW).hom := by
      rw [key J, key K]
      exact Scheme.IdealSheafData.comap_mono W.ι h
    have h2 : ((J.comap (schemesCurvesDef_70 γ W hW).ι).comap (schemeDef_276 γ W hW).hom).comap
          (schemeDef_276 γ W hW).inv
        ≤ ((K.comap (schemesCurvesDef_70 γ W hW).ι).comap (schemeDef_276 γ W hW).hom).comap
          (schemeDef_276 γ W hW).inv :=
      Scheme.IdealSheafData.comap_mono (schemeDef_276 γ W hW).inv h1
    rwa [schemes_curves_eq_of_ideal_scheme_lem_676, schemes_curves_eq_of_ideal_scheme_lem_676] at h2

private theorem schemes_curves_prop_of_scheme_lem_744 {X Y : Scheme.{u}} (U : X.Opens) (g : X ⟶ Y)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth (U.ι ≫ g) := by
  have : AlgebraicGeometry.Smooth g := hg
  infer_instance

private theorem schemes_curves_prop_of_scheme_lem_192 {X Y Z : Scheme.{u}} (e : X ≅ Y) (k : Y ⟶ Z)
    (hk : AlgebraicGeometry.Smooth (e.hom ≫ k)) : AlgebraicGeometry.Smooth k := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ k) := hk
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ k) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at h2

theorem schemes_curves_prop_of_surj_scheme_lem_14 {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : SchemesCurvesNs308.SchemesCurvesNs964 γ)
    (h : AlgebraicGeometry.Smooth (γ ≫ f)) : AlgebraicGeometry.Smooth f := by
  choose U hU hmem using fun b : ↥B => schemes_curves_exists_of_surj_lem_4 γ hγ b
  have htop : (⨆ b : ↥B, schemesCurvesDef_70 γ (U b) (hU b)) = ⊤ := by
    refine le_antisymm le_top ?_
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hmem x⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ b : ↥B, AlgebraicGeometry.Smooth ((schemesCurvesDef_70 γ (U b) (hU b)).ι ≫ f) := by
    intro b
    refine schemes_curves_prop_of_scheme_lem_192 (schemeDef_276 γ (U b) (hU b))
      ((schemesCurvesDef_70 γ (U b) (hU b)).ι ≫ f) ?_
    rw [schemes_curves_eq_lem_982 γ (U b) (hU b) f]
    exact schemes_curves_prop_of_scheme_lem_744 (U b) (γ ≫ f) h
  exact IsZariskiLocalAtSource.of_iSup_eq_top _ htop polynomial_rings_eq_of_mvpoly_poly_lem_560

private theorem schemes_curves_prop_of_scheme_lem_136 {X Y W : Scheme.{u}} (g : X ⟶ Y)
    (hg : SchemesCurvesNs308.SchemesCurvesNs964 g) (t : W ⟶ Y) :
    SchemesCurvesNs308.SchemesCurvesNs964 (Limits.pullback.snd g t) := by
  intro x
  obtain ⟨V, hxV, hV⟩ := hg ((Limits.pullback.fst g t).base x)
  have : IsOpenImmersion (V.ι ≫ g) := hV
  refine ⟨(Limits.pullback.fst g t) ⁻¹ᵁ V, hxV, ?_⟩
  have hsq : CategoryTheory.IsPullback
      (Limits.pullback.fst g t ∣_ V)
      (((Limits.pullback.fst g t) ⁻¹ᵁ V).ι ≫ Limits.pullback.snd g t)
      (V.ι ≫ g) t :=
    (AlgebraicGeometry.isPullback_morphismRestrict (Limits.pullback.fst g t) V).paste_vert
      (CategoryTheory.IsPullback.of_hasPullback g t)
  rw [← hsq.isoPullback_hom_snd]
  infer_instance

theorem schemes_curves_prop_of_ideal_surj_lem_12 {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    (Z : B.IdealSheafData)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : SchemesCurvesNs308.SchemesCurvesNs964 γ)
    (h : AlgebraicGeometry.Smooth ((Z.comap γ).subschemeι ≫ γ ≫ f)) :
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ f) := by
  have h1 : AlgebraicGeometry.Smooth (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) := by
    refine schemes_curves_prop_of_scheme_lem_192 (Z.comapIso γ)
      (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) ?_
    rw [← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst Z γ]
    exact h
  have h2 : AlgebraicGeometry.Smooth
      (Limits.pullback.snd γ Z.subschemeι ≫ Z.subschemeι ≫ f) := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc]
    exact h1
  exact schemes_curves_prop_of_surj_scheme_lem_14 (Limits.pullback.snd γ Z.subschemeι) (Z.subschemeι ≫ f)
    (schemes_curves_prop_of_scheme_lem_136 γ hγ Z.subschemeι) h2

private theorem schemes_curves_eq_of_scheme_lem_194 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : SchemesCurvesNs632 (γ ≫ q) V m) :
    ((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ schemesCurvesDef_378 k m
      = (schemesCurvesDef_70 γ W hW).ι ≫ q := by
  have h1 : (X.homOfLE hWV ≫ c.map) ≫ schemesCurvesDef_378 k m = W.ι ≫ γ ≫ q := by
    calc (X.homOfLE hWV ≫ c.map) ≫ schemesCurvesDef_378 k m
        = X.homOfLE hWV ≫ c.map ≫ schemesCurvesDef_378 k m := Category.assoc _ _ _
      _ = X.homOfLE hWV ≫ V.ι ≫ γ ≫ q := by rw [c.val_fld_5964]
      _ = (X.homOfLE hWV ≫ V.ι) ≫ γ ≫ q := (Category.assoc _ _ _).symm
      _ = W.ι ≫ γ ≫ q := by rw [Scheme.homOfLE_ι]
  calc ((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ schemesCurvesDef_378 k m
      = (schemeDef_276 γ W hW).inv ≫ (X.homOfLE hWV ≫ c.map) ≫ schemesCurvesDef_378 k m := by
        simp only [Category.assoc]
    _ = (schemeDef_276 γ W hW).inv ≫ W.ι ≫ γ ≫ q := by rw [h1]
    _ = (schemesCurvesDef_70 γ W hW).ι ≫ q := schemes_curves_eq_lem_1280 γ W hW q

private theorem schemes_curves_prop_of_scheme_lem_566 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : SchemesCurvesNs632 (γ ≫ q) V m) :
    AlgebraicGeometry.Etale ((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.val_fld_5402
  have : IsOpenImmersion (schemeDef_276 γ W hW).inv := inferInstance
  infer_instance

private noncomputable def schemeDef_50 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : SchemesCurvesNs632 (γ ≫ q) V m) :
    SchemesCurvesNs632 q (schemesCurvesDef_70 γ W hW) m where
  map := (schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV ≫ c.map
  val_fld_5964 := schemes_curves_eq_of_scheme_lem_194 q γ hWV hW c
  val_fld_5402 := schemes_curves_prop_of_scheme_lem_566 q γ hWV hW c

private theorem schemes_curves_eq_of_scheme_lem_612 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : SchemesCurvesNs632 (γ ≫ q) V m)
    (T : Finset (Fin m)) :
    (schemeDef_50 q γ hWV hW c).mvpolyPolyIdealDef_54 T
      = ((c.mvpolyPolyIdealDef_54 T).comap (X.homOfLE hWV)).comap (schemeDef_276 γ W hW).inv := by
  have e1 : ((c.mvpolyPolyIdealDef_54 T).comap (X.homOfLE hWV)).comap (schemeDef_276 γ W hW).inv
      = (c.mvpolyPolyIdealDef_54 T).comap ((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : (c.mvpolyPolyIdealDef_54 T).comap ((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV)
      = (idealDef_246 k m T).comap
          (((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map) := by
    rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, ← Scheme.IdealSheafData.comap_comp]
  have matrix_linear_eq_lem_9940 : (idealDef_246 k m T).comap
        (((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map)
      = (schemeDef_50 q γ hWV hW c).mvpolyPolyIdealDef_54 T :=
    congrArg (fun g => (idealDef_246 k m T).comap g)
      (Category.assoc (schemeDef_276 γ W hW).inv (X.homOfLE hWV) c.map)
  exact ((e1.trans e2).trans matrix_linear_eq_lem_9940).symm

private theorem schemes_curves_eq_of_ideal_scheme_lem_230 {X Y : Scheme.{u}} (γ : X ⟶ Y) {V W : X.Opens}
    (hWV : W ≤ V) (hW : IsOpenImmersion (W.ι ≫ γ)) (J : Y.IdealSheafData) :
    idealSchemeIdealDef_4 J (schemesCurvesDef_70 γ W hW)
      = ((idealSchemeIdealDef_4 (J.comap γ) V).comap (X.homOfLE hWV)).comap
          (schemeDef_276 γ W hW).inv := by
  have hcomp : (((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
      = (schemesCurvesDef_70 γ W hW).ι := by
    calc (((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
        = (schemeDef_276 γ W hW).inv ≫ (X.homOfLE hWV ≫ V.ι) ≫ γ := by
          simp only [Category.assoc]
      _ = (schemeDef_276 γ W hW).inv ≫ W.ι ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = (schemesCurvesDef_70 γ W hW).ι := schemes_curves_eq_lem_4008 γ W hW
  have e1 : (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (schemeDef_276 γ W hW).inv
      = ((J.comap γ).comap V.ι).comap ((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : ((J.comap γ).comap V.ι).comap ((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV)
      = (J.comap γ).comap (((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have matrix_linear_eq_lem_9940 : (J.comap γ).comap (((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι)
      = J.comap ((((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have matrix_linear_eq_lem_662 : J.comap ((((schemeDef_276 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ)
      = J.comap (schemesCurvesDef_70 γ W hW).ι := by rw [hcomp]
  show J.comap (schemesCurvesDef_70 γ W hW).ι
      = (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (schemeDef_276 γ W hW).inv
  exact ((e1.trans e2).trans (matrix_linear_eq_lem_9940.trans matrix_linear_eq_lem_662)).symm

theorem schemes_curves_prop_of_ideal_surj_lem_16 {k : Type u} [Field k] (p : B ⟶ Spec (CommRingCat.of k))
    (γ : A ⟶ B) [AlgebraicGeometry.Surjective γ]
    (hγ : SchemesCurvesNs308.SchemesCurvesNs964 γ)
    (Z : B.IdealSheafData) (L : List B.IdealSheafData)
    (h : SchemesCurvesBaseNs2 (γ ≫ p) (Z.comap γ) (L.map (fun D => D.comap γ))) :
    SchemesCurvesBaseNs2 p Z L := by
  intro x hx
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) x
  have h_mem_hyp_1664 : a ∈ (Z.comap γ).support := by
    rw [← supp_iff_of_ideal_lem_12]
    refine le_trans ?_ (schemes_curves_le_of_ideal_scheme_lem_180 γ Z a)
    rw [ha]
    exact (supp_iff_of_ideal_lem_12 Z x).mpr hx
  obtain ⟨V, h_subset_hyp_164, m, c, artinGaloisDef_1592, S, hinj, hnone, hsome, h_step_hyp_16490⟩ := h a h_mem_hyp_1664
  obtain ⟨IsArtinGaloisEqPred1428, h_step_hyp_37028, h_le_hyp_6554⟩ := hγ a
  have h_step_hyp_51422 : IsOpenImmersion (IsArtinGaloisEqPred1428.ι ≫ γ) := h_le_hyp_6554
  have hWV : V ⊓ IsArtinGaloisEqPred1428 ≤ V := inf_le_left
  have hWU : V ⊓ IsArtinGaloisEqPred1428 ≤ IsArtinGaloisEqPred1428 := inf_le_right
  have h_step_hyp_27878 : a ∈ V ⊓ IsArtinGaloisEqPred1428 := ⟨h_subset_hyp_164, h_step_hyp_37028⟩
  have h_eq_hyp_6166 : (V ⊓ IsArtinGaloisEqPred1428).ι ≫ γ = A.homOfLE hWU ≫ IsArtinGaloisEqPred1428.ι ≫ γ := by
    calc (V ⊓ IsArtinGaloisEqPred1428).ι ≫ γ = (A.homOfLE hWU ≫ IsArtinGaloisEqPred1428.ι) ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = A.homOfLE hWU ≫ IsArtinGaloisEqPred1428.ι ≫ γ := Category.assoc _ _ _
  have hW : IsOpenImmersion ((V ⊓ IsArtinGaloisEqPred1428).ι ≫ γ) := by
    rw [h_eq_hyp_6166]
    infer_instance
  have hmem : a ∈ Set.range ⇑(V ⊓ IsArtinGaloisEqPred1428).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact h_step_hyp_27878
  obtain ⟨w, hw⟩ := hmem
  have hxP : x ∈ schemesCurvesDef_70 γ (V ⊓ IsArtinGaloisEqPred1428) hW := by
    refine (scheme_eq_lem_330 γ (V ⊓ IsArtinGaloisEqPred1428) hW x).mpr ⟨w, ?_⟩
    have hc : ((V ⊓ IsArtinGaloisEqPred1428).ι ≫ γ).base w = γ.base ((V ⊓ IsArtinGaloisEqPred1428).ι.base w) := by simp
    rw [hc, hw, ha]
  have hlen : (L.map (fun D => D.comap γ)).length = L.length := by simp
  refine ⟨schemesCurvesDef_70 γ (V ⊓ IsArtinGaloisEqPred1428) hW, hxP, m, schemeDef_50 p γ hWV hW c, artinGaloisDef_1592, S,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti matrix_linear_eq_lem_4026
    exact hinj i (by rw [hlen]; exact hi) j (by rw [hlen]; exact hj) t hti matrix_linear_eq_lem_4026
  · intro i hi hni
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hnone i hi' hni
    rw [h2] at h1
    rw [schemes_curves_eq_of_ideal_scheme_lem_230 γ hWV hW (L[i]'hi), h1, Scheme.IdealSheafData.comap_top,
      Scheme.IdealSheafData.comap_top]
  · intro i hi t hti
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hsome i hi' t hti
    rw [h2] at h1
    rw [schemes_curves_eq_of_ideal_scheme_lem_230 γ hWV hW (L[i]'hi), h1, schemes_curves_eq_of_scheme_lem_612]
  · rw [schemes_curves_eq_of_ideal_scheme_lem_230 γ hWV hW Z, h_step_hyp_16490, schemes_curves_eq_of_scheme_lem_612]

private theorem schemes_curves_prop_lem_1256 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} [AlgebraicGeometry.Smooth p]
    (t : SchemesCurvesDataNs p I m E) :
    ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.Smooth (t.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [t.proj_zero]
      infer_instance
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have := ih (le_of_lt hj)
      have he : t.proj (j + 1) ≫ p = t.map j ≫ t.proj j ≫ p := by
        rw [t.schemes_curves_eq_lem_1588 j, Category.assoc]
      rw [he]
      exact schemes_curves_prop_lem_546 (t.schemes_curves_subset_lem j hj) (t.prop_fld_1030 j hj)

private theorem schemes_curves_le_of_ideal_scheme_lem_18 {k : Type u} [Field k] {X X' : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : SchemesCurvesNs430 X}
    (t : SchemesCurvesDataNs q (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28) :
    ∀ (i : ℕ) (hi : i ≤ t.length), t.schemesCurvesDef_724 D i hi ≫ d.proj i = t.proj i ≫ g := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_10, t.proj_zero]
      exact t.schemes_curves_eq_lem_3230 D
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h1 : t.schemesCurvesDef_724 D (j + 1) hi ≫ d.map j = t.map j ≫ t.schemesCurvesDef_724 D j (le_of_lt hj) :=
        t.schemes_curves_le_lem_426 D j hj
      have h2 : t.schemesCurvesDef_724 D j (le_of_lt hj) ≫ d.proj j = t.proj j ≫ g := ih (le_of_lt hj)
      calc t.schemesCurvesDef_724 D (j + 1) hi ≫ d.proj (j + 1)
          = t.schemesCurvesDef_724 D (j + 1) hi ≫ d.map j ≫ d.proj j := by rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588]
        _ = (t.schemesCurvesDef_724 D (j + 1) hi ≫ d.map j) ≫ d.proj j := (Category.assoc _ _ _).symm
        _ = (t.map j ≫ t.schemesCurvesDef_724 D j (le_of_lt hj)) ≫ d.proj j := by rw [h1]
        _ = t.map j ≫ t.schemesCurvesDef_724 D j (le_of_lt hj) ≫ d.proj j := Category.assoc _ _ _
        _ = t.map j ≫ t.proj j ≫ g := by rw [h2]
        _ = (t.map j ≫ t.proj j) ≫ g := (Category.assoc _ _ _).symm
        _ = t.proj (j + 1) ≫ g := by rw [t.schemes_curves_eq_lem_1588 j]

private theorem schemes_curves_prop_of_ideal_surj_lem {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : SchemesCurvesNs430 X}
    (t : SchemesCurvesDataNs (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      SchemesCurvesNs308.SchemesCurvesNs964 (D.comp i (t.schemes_curves_le_of_ideal_scheme_lem_50 hi)))
    (i : ℕ) (hi : i < t.length)
    (hmt : t.ideal i = (d.idealAbsDef_8 I m i).comap (t.schemesCurvesDef_724 D i (le_of_lt hi))) :
    d.idealAbsDef_8 I m i ≤ d.center i ^ m := by
  have : AlgebraicGeometry.Smooth (t.proj i ≫ g ≫ p) := schemes_curves_prop_lem_1256 t i (le_of_lt hi)
  have mvpoly_poly_ideal_exists_lem_42 : t.ideal i ≤ t.center i ^ m :=
    schemes_curves_le_of_ideal_supp_lem_8 (t.proj i ≫ g ≫ p) (t.center i) (t.ideal i) (t.boundary i)
      (t.schemes_curves_subset_lem i hi) m (t.prop_fld_1038 i hi)
  have : AlgebraicGeometry.Surjective (t.schemesCurvesDef_724 D i (le_of_lt hi)) :=
    t.surj_prop_lem_32 D i (le_of_lt hi)
  have hc : (d.center i).comap (t.schemesCurvesDef_724 D i (le_of_lt hi)) = t.center i :=
    (t.schemes_curves_eq_lem_1042 D i hi).symm
  refine schemes_curves_le_of_ideal_surj_lem (t.schemesCurvesDef_724 D i (le_of_lt hi)) (hcomp i (le_of_lt hi)) _ _ ?_
  calc (d.idealAbsDef_8 I m i).comap (t.schemesCurvesDef_724 D i (le_of_lt hi))
      = t.ideal i := hmt.symm
    _ ≤ t.center i ^ m := mvpoly_poly_ideal_exists_lem_42
    _ = ((d.center i).comap (t.schemesCurvesDef_724 D i (le_of_lt hi))) ^ m := by rw [hc]
    _ = (d.center i ^ m).comap (t.schemesCurvesDef_724 D i (le_of_lt hi)) :=
        (Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36 (d.center i) (t.schemesCurvesDef_724 D i (le_of_lt hi)) m).symm

private theorem schemes_curves_prop_of_ideal_surj_lem_2 {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : SchemesCurvesNs430 X}
    (t : SchemesCurvesDataNs (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (h_tot_deg_le_hyp_6 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      SchemesCurvesNs308.SchemesCurvesNs964 (D.comp i (t.schemes_curves_le_of_ideal_scheme_lem_50 hi))) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.idealAbsDef_8 I m i).comap (t.schemesCurvesDef_724 D i hi) := by
  have hlen : t.length = d.length := t.schemes_curves_eq_lem_4058 D
  intro i
  induction i with
  | zero =>
      intro hi
      have h0 : t.schemesCurvesDef_724 D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.schemes_curves_eq_lem_3230 D
      calc t.ideal 0 = (I.comap g).comap t.isoZero.hom := t.matrix_linear_eq_zero_of_mvpoly_poly_lem_48
        _ = I.comap (t.isoZero.hom ≫ g) := by rw [← Scheme.IdealSheafData.comap_comp]
        _ = I.comap (t.schemesCurvesDef_724 D 0 hi ≫ d.isoZero.hom) := by rw [h0]
        _ = (I.comap d.isoZero.hom).comap (t.schemesCurvesDef_724 D 0 hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (d.idealAbsDef_8 I m 0).comap (t.schemesCurvesDef_724 D 0 hi) := by rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h_le_hyp_3750 : t.ideal j = (d.idealAbsDef_8 I m j).comap (t.schemesCurvesDef_724 D j (le_of_lt hj)) :=
        ih (le_of_lt hj)
      have hle : d.idealAbsDef_8 I m j ≤ d.center j ^ m :=
        schemes_curves_prop_of_ideal_surj_lem t D hcomp j hj h_le_hyp_3750
      have h_lt_hyp_170 : j < d.length := by rw [← hlen]; exact hj
      have h_le_hyp_13216 : j + 1 ≤ d.length := h_lt_hyp_170
      have : IsLocallyNoetherian (d.obj (j + 1)) := h_tot_deg_le_hyp_6 (j + 1) h_le_hyp_13216
      obtain ⟨B, hB, -⟩ := ideal_eq_lem_192 (d.map j) (d.center j)
        (d.idealAbsDef_8 I m j) m (d.prop_fld_1030 j h_lt_hyp_170) hle
      have h_step_hyp_2700 : idealIdealSchemeDef_24 (d.map j) (d.center j) ^ m * d.idealAbsDef_8 I m (j + 1)
          = (d.idealAbsDef_8 I m j).comap (d.map j) := d.schemes_curves_eq_of_ideal_scheme_lem_278 I m j ⟨B, hB⟩
      have abs_eq_lem_1044 : t.schemesCurvesDef_724 D (j + 1) hi ≫ d.map j = t.map j ≫ t.schemesCurvesDef_724 D j (le_of_lt hj) :=
        t.schemes_curves_le_lem_426 D j hj
      have h_step_hyp_41356 : idealIdealSchemeDef_24 (t.map j) (t.center j)
          = (idealIdealSchemeDef_24 (d.map j) (d.center j)).comap (t.schemesCurvesDef_724 D (j + 1) hi) :=
        t.schemes_curves_le_lem_162 D j hj
      have key : idealIdealSchemeDef_24 (t.map j) (t.center j) ^ m * t.ideal (j + 1)
          = idealIdealSchemeDef_24 (t.map j) (t.center j) ^ m *
              (d.idealAbsDef_8 I m (j + 1)).comap (t.schemesCurvesDef_724 D (j + 1) hi) := by
        calc idealIdealSchemeDef_24 (t.map j) (t.center j) ^ m * t.ideal (j + 1)
            = (t.ideal j).comap (t.map j) := t.prop_fld_1732 j hj
          _ = ((d.idealAbsDef_8 I m j).comap (t.schemesCurvesDef_724 D j (le_of_lt hj))).comap (t.map j) := by
              rw [h_le_hyp_3750]
          _ = (d.idealAbsDef_8 I m j).comap (t.map j ≫ t.schemesCurvesDef_724 D j (le_of_lt hj)) := by
              rw [← Scheme.IdealSheafData.comap_comp]
          _ = (d.idealAbsDef_8 I m j).comap (t.schemesCurvesDef_724 D (j + 1) hi ≫ d.map j) := by rw [abs_eq_lem_1044]
          _ = ((d.idealAbsDef_8 I m j).comap (d.map j)).comap (t.schemesCurvesDef_724 D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
          _ = (idealIdealSchemeDef_24 (d.map j) (d.center j) ^ m *
                d.idealAbsDef_8 I m (j + 1)).comap (t.schemesCurvesDef_724 D (j + 1) hi) := by rw [h_step_hyp_2700]
          _ = (idealIdealSchemeDef_24 (d.map j) (d.center j) ^ m).comap (t.schemesCurvesDef_724 D (j + 1) hi) *
                (d.idealAbsDef_8 I m (j + 1)).comap (t.schemesCurvesDef_724 D (j + 1) hi) :=
              Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502 _ _ _
          _ = ((idealIdealSchemeDef_24 (d.map j) (d.center j)).comap (t.schemesCurvesDef_724 D (j + 1) hi)) ^ m *
                (d.idealAbsDef_8 I m (j + 1)).comap (t.schemesCurvesDef_724 D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36]
          _ = idealIdealSchemeDef_24 (t.map j) (t.center j) ^ m *
                (d.idealAbsDef_8 I m (j + 1)).comap (t.schemesCurvesDef_724 D (j + 1) hi) := by rw [h_step_hyp_41356]
      exact schemes_curves_eq_of_ideal_scheme_lem_1070
        (schemes_curves_prop_of_ideal_scheme_lem_522 (t.prop_fld_1030 j hj)) m key

private theorem schemes_curves_prop_of_ideal_surj_lem_8 {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (g : X' ⟶ X)
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : SchemesCurvesNs430 X)
    (t : SchemesCurvesDataNs (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (h_tot_deg_le_hyp_6 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (h_step_hyp_47464 : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      SchemesCurvesNs308.SchemesCurvesNs964 (D.comp i (t.schemes_curves_le_of_ideal_scheme_lem_50 hi))) :
    d.SchemesCurvesNs808 p I m E := by
  have hlen : t.length = d.length := t.schemes_curves_eq_lem_4058 D
  have h_step_hyp_10114 : ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.idealAbsDef_8 I m i).comap (t.schemesCurvesDef_724 D i hi) :=
    schemes_curves_prop_of_ideal_surj_lem_2 t D h_tot_deg_le_hyp_6 hcomp
  have hle : ∀ i : ℕ, i < t.length → d.idealAbsDef_8 I m i ≤ d.center i ^ m := by
    intro i hi
    exact schemes_curves_prop_of_ideal_surj_lem t D hcomp i hi (h_step_hyp_10114 i (le_of_lt hi))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i coreArithmeticDef_2274
    have hi : i < t.length := by rw [hlen]; exact coreArithmeticDef_2274
    have h_step_hyp_41728 : i + 1 ≤ d.length := coreArithmeticDef_2274
    have : IsLocallyNoetherian (d.obj (i + 1)) := h_tot_deg_le_hyp_6 (i + 1) h_step_hyp_41728
    obtain ⟨B, hB, -⟩ := ideal_eq_lem_192 (d.map i) (d.center i)
      (d.idealAbsDef_8 I m i) m (d.prop_fld_1030 i coreArithmeticDef_2274) (hle i hi)
    exact ⟨B, hB⟩
  · intro i coreArithmeticDef_2274
    have hi : i < t.length := by rw [hlen]; exact coreArithmeticDef_2274
    exact supp_subset_of_ideal_scheme_lem_20 (d.center i) (d.idealAbsDef_8 I m i) m (hle i hi)
  · intro i coreArithmeticDef_2274
    have hi : i < t.length := by rw [hlen]; exact coreArithmeticDef_2274
    have : AlgebraicGeometry.Surjective (t.schemesCurvesDef_724 D i (le_of_lt hi)) :=
      t.surj_prop_lem_32 D i (le_of_lt hi)
    refine schemes_curves_prop_of_ideal_surj_lem_12 (t.schemesCurvesDef_724 D i (le_of_lt hi)) (d.proj i ≫ p) (d.center i)
      (hcomp i (le_of_lt hi)) ?_
    have hc : (d.center i).comap (t.schemesCurvesDef_724 D i (le_of_lt hi)) = t.center i :=
      (t.schemes_curves_eq_lem_1042 D i hi).symm
    have hpr : t.schemesCurvesDef_724 D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, schemes_curves_le_of_ideal_scheme_lem_18 t D i (le_of_lt hi), Category.assoc]
    rw [hc, hpr]
    exact t.schemes_curves_subset_lem_8 i hi
  · intro i coreArithmeticDef_2274
    have hi : i < t.length := by rw [hlen]; exact coreArithmeticDef_2274
    have : AlgebraicGeometry.Surjective (t.schemesCurvesDef_724 D i (le_of_lt hi)) :=
      t.surj_prop_lem_32 D i (le_of_lt hi)
    refine schemes_curves_prop_of_ideal_surj_lem_16 (d.proj i ≫ p) (t.schemesCurvesDef_724 D i (le_of_lt hi))
      (hcomp i (le_of_lt hi)) (d.center i) (d.idealAbsDef_24 E i) ?_
    have hc : (d.center i).comap (t.schemesCurvesDef_724 D i (le_of_lt hi)) = t.center i :=
      (t.schemes_curves_eq_lem_1042 D i hi).symm
    have hb : (d.idealAbsDef_24 E i).map (fun A => A.comap (t.schemesCurvesDef_724 D i (le_of_lt hi))) = t.boundary i :=
      (t.schemes_curves_eq_lem_1220 D h_tot_deg_le_hyp_6 h_step_hyp_47464 i (le_of_lt hi)).symm
    have hpr : t.schemesCurvesDef_724 D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, schemes_curves_le_of_ideal_scheme_lem_18 t D i (le_of_lt hi), Category.assoc]
    rw [hc, hb, hpr]
    exact t.schemes_curves_subset_lem i hi

theorem schemes_curves_prop_of_surj_lem_12 (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop)
    (h_step_hyp_62886 : ℕ → SchemesCurvesNs54.{u}) (T : SchemesCurvesNs932.{u})
    (h : SchemesCurvesNs308.MatrixLinearNs104 P T)
    [CharZero T.base]
    [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    [AlgebraicGeometry.Smooth (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)]
    [AlgebraicGeometry.Surjective (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (h_step_hyp_39298 : SchemesCurvesNs308.SchemesCurvesNs964 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid))
    (h_step_hyp_736 : 1 ≤ SchemesCurvesNs504.schemesCurvesDef_746 T)
    (d : SchemesCurvesNs430 T.scheme)
    (hpb : SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
      (SchemesCurvesNs308.schemesCurvesDef_60 hinv h_step_hyp_62886 T h.valid).toSchemesCurvesNs430.schemesCurvesDef_28 d.schemesCurvesDef_28)
    (h_tot_deg_le_hyp_6 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (h_step_hyp_47464 : ∀ i ≤ (SchemesCurvesNs308.schemesCurvesDef_60 hinv h_step_hyp_62886 T h.valid).length,
      IsLocallyNoetherian ((SchemesCurvesNs308.schemesCurvesDef_60 hinv h_step_hyp_62886 T h.valid).obj i))
    (hcomp : ∀ D : SchemesCurvesNs506 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
        (SchemesCurvesNs308.schemesCurvesDef_60 hinv h_step_hyp_62886 T h.valid).schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28,
      ∀ (i : ℕ) (hi : i ≤ (SchemesCurvesNs308.schemesCurvesDef_60 hinv h_step_hyp_62886 T h.valid).length),
        SchemesCurvesNs308.SchemesCurvesNs964
          (D.comp i ((SchemesCurvesNs308.schemesCurvesDef_60 hinv h_step_hyp_62886 T h.valid).schemes_curves_le_of_ideal_scheme_lem_50 hi))) :
    d.SchemesCurvesNs808 T.schemesCurvesDef_52 (SchemesCurvesNs504.IsIdealIdealLePred T h.valid)
      (SchemesCurvesNs504.schemesCurvesDef_746 T) T.boundary := by
  have : AlgebraicGeometry.Flat (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid) := inferInstance
  have D : SchemesCurvesNs506 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
      (SchemesCurvesNs308.schemesCurvesDef_60 hinv h_step_hyp_62886 T h.valid).schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28 :=
    hpb.schemeDef_22
  exact schemes_curves_prop_of_ideal_surj_lem_8 T.schemesCurvesDef_52 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
    (SchemesCurvesNs504.IsIdealIdealLePred T h.valid) (SchemesCurvesNs504.schemesCurvesDef_746 T) T.boundary d
    (SchemesCurvesNs308.schemesCurvesDef_60 hinv h_step_hyp_62886 T h.valid) D h_tot_deg_le_hyp_6 h_step_hyp_47464 (hcomp D)

end SchemesCurvesNs936
