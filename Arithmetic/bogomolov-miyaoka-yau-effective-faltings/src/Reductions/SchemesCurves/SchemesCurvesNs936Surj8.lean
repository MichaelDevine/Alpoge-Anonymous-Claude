import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs294
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart15
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart57
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936Card62
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem surj_prop_lem_8 {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective (CommRingCat.Hom.hom e.inv) := by
  intro a
  refine ⟨CommRingCat.Hom.hom e.hom a, ?_⟩
  simp

private theorem surj_prop_of_ideal_scheme_lem {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) :
    Function.Surjective (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) := by
  rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.coe_comp]
  exact (surj_prop_lem_8 (I.subschemeObjIso U)).comp Ideal.Quotient.mk_surjective

theorem schemes_curves_prop_of_ideal_scheme_lem_434 {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (I : Y.IdealSheafData) : IsLocallyNoetherian I.subscheme := by
  refine isLocallyNoetherian_of_affine_cover
    (S := fun U : Y.affineOpens =>
      (⟨I.subschemeι ⁻¹ᵁ (U : Y.Opens), schemes_curves_prop_of_ideal_scheme_lem_30 I U.2⟩ :
        I.subscheme.affineOpens)) ?_ ?_
  · ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx : I.subschemeι.base x ∈ (⨆ V : Y.affineOpens, (V : Y.Opens)) := by
      rw [iSup_affineOpens_eq_top Y]
      trivial
    obtain ⟨V, hV⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨V, hV⟩
  · intro U
    have := IsLocallyNoetherian.component_noetherian U
    exact isNoetherianRing_of_surjective _ _ _ (surj_prop_of_ideal_scheme_lem I U)

theorem supp_prop_of_ideal_scheme_lem_6 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    (U : Y.Opens) (x : Y) (hx : x ∈ U) (h : idealSchemeIdealDef_4 D U = ⊤) : x ∉ D.support :=
  Scheme.IdealSheafData.supp_prop_of_ideal_lem_6 D h hx

private theorem schemes_curves_eq_of_ideal_lem_200 {R S : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ R)
    (hfg : f ≫ g = 𝟙 R) {I J : Ideal R}
    (hIJ : Ideal.map (CommRingCat.Hom.hom f) I = Ideal.map (CommRingCat.Hom.hom f) J) : I = J := by
  have key : ∀ K : Ideal R,
      Ideal.map (CommRingCat.Hom.hom g) (Ideal.map (CommRingCat.Hom.hom f) K) = K := by
    intro K
    rw [Ideal.map_map, ← CommRingCat.hom_comp, hfg, CommRingCat.hom_id, Ideal.map_id]
  rw [← key I, hIJ, key J]

private theorem schemes_curves_eq_of_scheme_lem_392 {Y : Scheme.{u}} {P : (Y.Opens)ᵒᵖ} (f : P ⟶ P) :
    Y.presheaf.map f = 𝟙 (Y.presheaf.obj P) := by
  have hf : f = 𝟙 P := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hf, CategoryTheory.Functor.map_id]

private theorem schemes_curves_eq_of_scheme_lem_402 {Y : Scheme.{u}} {P Q R : (Y.Opens)ᵒᵖ}
    (f : P ⟶ Q) (g : Q ⟶ R) (h : R ⟶ P) :
    (Y.presheaf.map f ≫ Y.presheaf.map g) ≫ Y.presheaf.map h = 𝟙 (Y.presheaf.obj P) := by
  rw [← Y.presheaf.map_comp, ← Y.presheaf.map_comp]
  exact schemes_curves_eq_of_scheme_lem_392 _

theorem schemes_curves_eq_of_ideal_scheme_lem_892 {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (V : Y.affineOpens) (h : idealSchemeIdealDef_4 A (V : Y.Opens) = idealSchemeIdealDef_4 B (V : Y.Opens)) :
    A.ideal V = B.ideal V := by
  have : IsAffine (Scheme.Opens.toScheme (V : Y.Opens)) := V.2
  have e : (⊤ : (Scheme.Opens.toScheme (V : Y.Opens)).Opens) ≤
      Scheme.Opens.ι (V : Y.Opens) ⁻¹ᵁ (V : Y.Opens) := by
    intro x _
    exact x.2
  have h' : A.comap (Scheme.Opens.ι (V : Y.Opens)) = B.comap (Scheme.Opens.ι (V : Y.Opens)) := by
    simpa only [schemes_curves_eq_of_ideal_scheme_lem_962] using h
  have hA := AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 A
    (Scheme.Opens.ι (V : Y.Opens)) V ⟨⊤, isAffineOpen_top _⟩ e
  have hB := AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 B
    (Scheme.Opens.ι (V : Y.Opens)) V ⟨⊤, isAffineOpen_top _⟩ e
  rw [h'] at hA
  refine (schemes_curves_eq_of_ideal_lem_200
    (Scheme.Hom.appLE (Scheme.Opens.ι (V : Y.Opens)) (V : Y.Opens) ⊤ e)
    (Scheme.Opens.topIso (V : Y.Opens)).hom ?_ (hB.symm.trans hA)).symm
  simp [AlgebraicGeometry.Scheme.Hom.appLE]
  exact schemes_curves_eq_of_scheme_lem_402 _ _ _

private def idealIdealDef_40 {R : Type*} [CommRing R] (J : Ideal R) (x : R) : Ideal R where
  carrier := {r | r * x ∈ J}
  add_mem' := fun {a b} ha hb => by
    show (a + b) * x ∈ J
    rw [add_mul]
    exact J.add_mem ha hb
  zero_mem' := by
    show (0 : R) * x ∈ J
    rw [zero_mul]
    exact J.zero_mem
  smul_mem' := fun c a ha => by
    show (c • a) * x ∈ J
    rw [smul_eq_mul, mul_assoc]
    exact J.mul_mem_left c ha

private theorem schemes_curves_iff_of_ideal_lem_20 {R : Type*} [CommRing R] (J : Ideal R) (x r : R) :
    r ∈ idealIdealDef_40 J x ↔ r * x ∈ J := Iff.rfl

private theorem schemes_curves_mem_of_ideal_lem_6 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : R) [IsLocalization.Away f S] (J : Ideal R) (x : R)
    (hx : algebraMap R S x ∈ Ideal.map (algebraMap R S) J) : ∃ n : ℕ, f ^ n * x ∈ J := by
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) S] at hx
  obtain ⟨⟨a, m⟩, hxa⟩ := hx
  rw [← map_mul] at hxa
  obtain ⟨c, hcx⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) S).mp hxa
  obtain ⟨q, hq⟩ := m.2
  obtain ⟨p, hp⟩ := c.2
  refine ⟨p + q, ?_⟩
  have key : f ^ (p + q) * x = (c : R) * (x * (m : R)) := by
    rw [← hp, ← hq]; ring
  rw [key, hcx]
  exact J.mul_mem_left _ a.2

private theorem schemes_curves_le_of_ideal_scheme_lem_92 {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, idealSchemeIdealDef_4 A (U i) = idealSchemeIdealDef_4 B (U i))
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := by
  intro x hx
  have hV : IsAffineOpen (V : Y.Opens) := V.2
  obtain ⟨T, hT⟩ :
      ∃ T : Ideal ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens))),
        ∀ r, r ∈ T ↔ r * x ∈ B.ideal V :=
    ⟨idealIdealDef_40 (B.ideal V) x, schemes_curves_iff_of_ideal_lem_20 (B.ideal V) x⟩
  have hcover : (V : Y.Opens) ≤
      ⨆ g : (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))),
        Y.basicOpen (g : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) := by
    intro y hy
    have hy' : y ∈ (⨆ i, U i) := by rw [hU]; trivial
    obtain ⟨i, hyi⟩ := Opens.mem_iSup.mp hy'
    obtain ⟨f, h_val_hyp_300, hyf⟩ := hV.exists_basicOpen_le (⟨y, hyi⟩ : ↥(U i)) hy
    have hAB : A.ideal (Y.affineBasicOpen f) = B.ideal (Y.affineBasicOpen f) :=
      schemes_curves_eq_of_ideal_scheme_lem_892 A B (Y.affineBasicOpen f)
        (schemes_curves_eq_of_ideal_scheme_lem_942 h_val_hyp_300 (h i))
    have := hV.isLocalization_basicOpen f
    have halg : algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f))) =
        (Y.presheaf.map (CategoryTheory.homOfLE (Y.basicOpen_le f)).op).hom := rfl
    have hmem : algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f))) x ∈
        Ideal.map (algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f)))) (B.ideal V) := by
      rw [halg, B.map_ideal_basicOpen V f, ← hAB, ← A.map_ideal_basicOpen V f]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨n, hn⟩ := schemes_curves_mem_of_ideal_lem_6 f (B.ideal V) x hmem
    have h_eq_hyp_538 : f ^ (n + 1) ∈ T := by
      have hmul : f ^ (n + 1) * x ∈ B.ideal V := by
        have hfx : f ^ (n + 1) * x = f * (f ^ n * x) := by ring
        rw [hfx]
        exact Ideal.mul_mem_left _ _ hn
      exact (hT _).mpr hmul
    have hyg : y ∈ Y.basicOpen (f ^ (n + 1)) := by
      rw [AlgebraicGeometry.Scheme.basicOpen_pow]
      · exact hyf
      · exact Nat.succ_pos n
    exact Opens.mem_iSup.mpr ⟨⟨f ^ (n + 1), h_eq_hyp_538⟩, hyg⟩
  have h_mem_hyp_2074 : Ideal.span (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) = ⊤ :=
    hV.self_le_iSup_basicOpen_iff.mp hcover
  have h_step_hyp_34462 : T = ⊤ := by
    rw [← Ideal.span_eq T, h_mem_hyp_2074]
  have h1 : (1 : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) ∈ T := by
    rw [h_step_hyp_34462]; exact Submodule.mem_top
  have h2 := (hT 1).mp h1
  rwa [one_mul] at h2

theorem schemes_curves_eq_of_ideal_scheme_lem_136 {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, idealSchemeIdealDef_4 A (U i) = idealSchemeIdealDef_4 B (U i)) : A = B :=
  AlgebraicGeometry.Scheme.IdealSheafData.ext
    (funext fun V =>
      le_antisymm (schemes_curves_le_of_ideal_scheme_lem_92 A B U hU h V)
        (schemes_curves_le_of_ideal_scheme_lem_92 B A U hU (fun i => (h i).symm) V))

theorem schemes_curves_eq_of_ideal_scheme_lem_168 {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (h : ∀ x : Y, ∃ U : Y.Opens, x ∈ U ∧ idealSchemeIdealDef_4 A U = idealSchemeIdealDef_4 B U) : A = B := by
  choose U hxU hAB using h
  refine schemes_curves_eq_of_ideal_scheme_lem_136 A B U ?_ hAB
  ext x
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  exact Opens.mem_iSup.mpr ⟨x, hxU x⟩

private theorem schemes_curves_eq_zero_of_ideal_scheme_lem_6 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) (V : I.subscheme.Opens)
    (e : V ≤ (Opens.map I.subschemeι.base).obj (U : Y.Opens))
    {t : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))} (ht : t ∈ I.ideal U) :
    (CommRingCat.Hom.hom (I.subschemeι.appLE (U : Y.Opens) V e)) t = 0 := by
  have happ : (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) t = 0 := by
    rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom, Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero]
  have hcomp : I.subschemeι.appLE (U : Y.Opens) V e =
      I.subschemeι.app (U : Y.Opens) ≫ I.subscheme.presheaf.map (homOfLE e).op := rfl
  rw [hcomp, CommRingCat.hom_comp, RingHom.comp_apply, happ, map_zero]

private theorem schemes_curves_eq_of_ideal_scheme_lem_328 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens)
    (h1 : (1 : ↑(I.subscheme.presheaf.obj
      (Opposite.op ((Opens.map I.subschemeι.base).obj (U : Y.Opens))))) = 0) :
    I.ideal U = ⊤ := by
  have happ : (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) 1 = 0 := by
    rw [map_one]
    exact h1
  rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, RingHom.comp_apply,
    CommRingCat.hom_ofHom] at happ
  have h2 := congrArg (CommRingCat.Hom.hom (I.subschemeObjIso U).hom) happ
  have h4 : (CommRingCat.Hom.hom (I.subschemeObjIso U).hom) 0 = 0 := map_zero _
  have h5 := CommRingCat.hom_inv_apply (I.subschemeObjIso U)
      ((Ideal.Quotient.mk (I.ideal U)) (1 : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))))
  have h3 : (Ideal.Quotient.mk (I.ideal U))
      (1 : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))) = 0 :=
    h5.symm.trans (h2.trans h4)
  exact (Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h3)

theorem schemes_curves_mem_of_ideal_supp_lem_6 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (hU : IsAffineOpen U)
    (c : SchemesCurvesNs632 p U m) (Z H : X.IdealSheafData) (S : Finset (Fin m)) (a : Fin m)
    (h_mem_hyp_2262 : H ≤ Z) (hH : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {a})
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (x : X) (hxU : x ∈ U) (h_step_hyp_54742 : x ∈ Z.support) : a ∈ S := by
  by_contra ha
  obtain ⟨i, hi⟩ := card_eq_lem_482 m S ha
  have h_eq_hyp_9546 := c.ideal_eq_lem_158 hU H {a} hH
  have h_mem_hyp_2690 : c.artinGaloisDef_50 a ∈ H.ideal ⟨U, hU⟩ := by
    rw [h_eq_hyp_9546]
    refine Ideal.subset_span ⟨a, ?_, rfl⟩
    simp
  have hmem : c.artinGaloisDef_50 a ∈ Z.ideal ⟨U, hU⟩ := h_mem_hyp_2262 ⟨U, hU⟩ h_mem_hyp_2690
  have hV : IsAffineOpen ((Opens.map Z.subschemeι.base).obj U) :=
    schemes_curves_prop_of_ideal_scheme_lem_30 Z hU
  have h_step_hyp_46074 : (c.cardIdealDef hU Z S IsConvexMeasureExistsPred82).artinGaloisDef_50 i = 0 := by
    rw [SchemesCurvesNs632.schemes_curves_eq_of_ideal_card_lem, hi]
    exact schemes_curves_eq_zero_of_ideal_scheme_lem_6 Z ⟨U, hU⟩ _ _ hmem
  have hnz := schemes_curves_mem_of_scheme_lem_6 hV (c.cardIdealDef hU Z S IsConvexMeasureExistsPred82) i
  have h1 := (mem_nonZeroDivisors_iff.mp hnz).1 1 (by rw [h_step_hyp_46074, zero_mul])
  have htop : Z.ideal ⟨U, hU⟩ = ⊤ := schemes_curves_eq_of_ideal_scheme_lem_328 Z ⟨U, hU⟩ h1
  exact supp_prop_of_ideal_scheme_lem_6 Z U x hxU
    ((Scheme.IdealSheafData.schemes_curves_iff_of_ideal_scheme_lem_22 Z hU).mpr htop) h_step_hyp_54742

private theorem schemes_curves_eq_of_ideal_closed_lem {X X₁ S : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (H : X.IdealSheafData)
    (det_exists_lem_30 : j.ker = H) :
    ∃ q : (idealIdealSchemeDef_4 π Z H).subscheme ⟶ S,
      q ≫ j = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π := by
  subst det_exists_lem_30
  exact schemes_curves_eq_of_ideal_closed_lem_4 j π Z

theorem schemes_curves_eq_of_ideal_scheme_lem_118 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    ∃ q : (idealIdealSchemeDef_4 π Z H).subscheme ⟶ H.subscheme,
      q ≫ H.subschemeι = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π :=
  schemes_curves_eq_of_ideal_closed_lem π Z H.subschemeι H
    (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι H)

def idealSchemeDef_38 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    (idealIdealSchemeDef_4 π Z H).subscheme ⟶ H.subscheme :=
  (schemes_curves_eq_of_ideal_scheme_lem_118 π Z H).choose

theorem schemes_curves_eq_of_ideal_scheme_lem_574 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    idealSchemeDef_38 π Z H ≫ H.subschemeι = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π :=
  (schemes_curves_eq_of_ideal_scheme_lem_118 π Z H).choose_spec

private theorem schemes_curves_prop_of_ideal_closed_lem_30 {X X₁ S : Scheme.{u}} [IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (H : X.IdealSheafData) (det_exists_lem_30 : j.ker = H)
    (hπ : SchemesCurvesNs742 π Z) (q : (idealIdealSchemeDef_4 π Z H).subscheme ⟶ S)
    (hq : q ≫ j = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π) :
    SchemesCurvesNs742 q (Z.comap j) := by
  subst det_exists_lem_30
  have h2 : q ≫ j = idealClosedDef j π Z ≫ j := by
    rw [hq, schemes_curves_eq_of_ideal_closed_lem_16]
  have h_step_hyp_62604 : q = idealClosedDef j π Z := (cancel_mono j).mp h2
  rw [h_step_hyp_62604]
  exact schemes_curves_prop_of_ideal_closed_lem_46 j π Z hπ

theorem schemes_curves_prop_of_ideal_scheme_lem_378 {X X₁ : Scheme.{u}} [IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z H : X.IdealSheafData) (hπ : SchemesCurvesNs742 π Z) :
    SchemesCurvesNs742 (idealSchemeDef_38 π Z H) (Z.comap H.subschemeι) :=
  schemes_curves_prop_of_ideal_closed_lem_30 π Z H.subschemeι H
    (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι H) hπ
    (idealSchemeDef_38 π Z H) (schemes_curves_eq_of_ideal_scheme_lem_574 π Z H)

theorem schemes_curves_eq_of_ideal_scheme_lem_1094 {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A = B) :
    ∃ e : A.subscheme ≅ B.subscheme, e.hom ≫ B.subschemeι = A.subschemeι := by
  subst h
  exact ⟨Iso.refl _, by rw [Iso.refl_hom, Category.id_comp]⟩

private theorem supp_mem_of_ideal_scheme_lem_14 {X : Scheme.{u}} (I : X.IdealSheafData)
    (x : I.subscheme) : I.subschemeι.base x ∈ (I.support : Set X) := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact Set.mem_range_self x

private theorem schemes_curves_eq_of_scheme_lem_970 {X : Scheme.{u}} {k : Type u} [Field k]
    {p₁ p₂ : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c₁ : SchemesCurvesNs632 p₁ U m) (c₂ : SchemesCurvesNs632 p₂ U m) (h : c₁.map = c₂.map) (T : Finset (Fin m)) :
    c₁.mvpolyPolyIdealDef_54 T = c₂.mvpolyPolyIdealDef_54 T := by
  rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210]
  exact congrArg (fun f => (idealDef_246 k m T).comap f) h

private theorem schemes_curves_eq_of_ideal_supp_lem_4 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z (H :: E)) (D : X.IdealSheafData) (hD : D ∈ E) (y : X)
    (hy : y ∈ Z.support) :
    ∃ (U : X.Opens) (_ : y ∈ U) (_ : IsAffineOpen U) (m : ℕ) (c : SchemesCurvesNs632 p U m)
      (S : Finset (Fin m)) (_ : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S),
      idealSchemeIdealDef_4 H U = ⊤ ∨ ∃ a : Fin m, idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {a} ∧
        (idealSchemeIdealDef_4 D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {b}) := by
  obtain ⟨U, hyU, m, c, IsIntegralExistsPred, S, hinj, hnone, hsome, IsConvexMeasureExistsPred82⟩ := h_step_hyp_59650 y hy
  obtain ⟨i, hi, h_lt_hyp_2190⟩ : ∃ (i : ℕ) (h : i < E.length), E[i] = D := List.mem_iff_getElem.mp hD
  have h_eq_hyp_2556 : 0 < (H :: E).length := by rw [List.length_cons]; omega
  have h_lt_hyp_1980 : i + 1 < (H :: E).length := by rw [List.length_cons]; omega
  have h_ne_zero_hyp_280 : ∀ t : Fin m, IsIntegralExistsPred 0 = some t → idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {t} := by
    intro t ht
    have h := hsome 0 h_eq_hyp_2556 t ht
    rw [List.getElem_cons_zero] at h
    exact h
  have h_le_hyp_10888 : IsIntegralExistsPred 0 = none → idealSchemeIdealDef_4 H U = ⊤ := by
    intro ht
    have h := hnone 0 h_eq_hyp_2556 ht
    rw [List.getElem_cons_zero] at h
    exact h
  have hD0 : ∀ t : Fin m, IsIntegralExistsPred (i + 1) = some t → idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {t} := by
    intro t ht
    have h := hsome (i + 1) h_lt_hyp_1980 t ht
    simp only [List.getElem_cons_succ] at h
    rw [h_lt_hyp_2190] at h
    exact h
  have h_exists_hyp_264 : IsIntegralExistsPred (i + 1) = none → idealSchemeIdealDef_4 D U = ⊤ := by
    intro ht
    have h := hnone (i + 1) h_lt_hyp_1980 ht
    simp only [List.getElem_cons_succ] at h
    rw [h_lt_hyp_2190] at h
    exact h
  obtain ⟨V, h_step_hyp_28078, hyV, h_step_hyp_33630⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hyU
  refine ⟨V, hyV, h_step_hyp_28078, m, c.core_arithmetic_prop_of_inj_lem h_step_hyp_33630, S,
    schemes_curves_eq_of_ideal_lem_314 h_step_hyp_33630 c Z S IsConvexMeasureExistsPred82, ?_⟩
  cases h0 : IsIntegralExistsPred 0 with
  | none => exact Or.inl (schemes_curves_eq_of_ideal_scheme_lem_806 H h_step_hyp_33630 (h_le_hyp_10888 h0))
  | some t =>
      refine Or.inr ⟨t, schemes_curves_eq_of_ideal_lem_314 h_step_hyp_33630 c H {t} (h_ne_zero_hyp_280 t h0), ?_⟩
      cases h1 : IsIntegralExistsPred (i + 1) with
      | none => exact Or.inl (schemes_curves_eq_of_ideal_scheme_lem_806 D h_step_hyp_33630 (h_exists_hyp_264 h1))
      | some t' =>
          refine Or.inr ⟨t', ?_, schemes_curves_eq_of_ideal_lem_314 h_step_hyp_33630 c D {t'} (hD0 t' h1)⟩
          intro h_ne_hyp_304
          subst h_ne_hyp_304
          have hz := hinj 0 h_eq_hyp_2556 (i + 1) h_lt_hyp_1980 t' h0 h1
          omega

private theorem schemes_curves_not_of_ideal_scheme_lem {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X)
    (Z H : X.IdealSheafData) (hπ : SchemesCurvesNs742 π Z)
    {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m) {S : Finset (Fin m)}
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (h_step_hyp_55760 : idealSchemeIdealDef_4 H U = ⊤)
    (x : (idealIdealSchemeDef_4 π Z H).subscheme)
    (hxU : (idealIdealSchemeDef_4 π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) : False := by
  obtain ⟨s, hs, hmem⟩ := schemes_curves_exists_of_ideal_scheme_lem_2 π c S hπ IsConvexMeasureExistsPred82
    ((idealIdealSchemeDef_4 π Z H).subschemeι.base x) hxU
  have htop : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H)
      (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).domain = ⊤ :=
    (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).schemes_curves_eq_of_ideal_lem_508 Z H h_step_hyp_55760
  exact supp_prop_of_ideal_scheme_lem_6 (idealIdealSchemeDef_4 π Z H)
    (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).domain
    ((idealIdealSchemeDef_4 π Z H).subschemeι.base x) hmem htop
    (supp_mem_of_ideal_scheme_lem_14 (idealIdealSchemeDef_4 π Z H) x)

private theorem schemes_curves_mem_of_ideal_supp_lem_16 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData)
    (q : (idealIdealSchemeDef_4 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (x : (idealIdealSchemeDef_4 π Z H).subscheme)
    (hx : π.base ((idealIdealSchemeDef_4 π Z H).subschemeι.base x) ∉ Z.support) :
    ∃ W : (idealIdealSchemeDef_4 π Z H).subscheme.Opens, x ∈ W ∧
      idealSchemeIdealDef_4 ((idealIdealSchemeDef_4 π Z D).comap (idealIdealSchemeDef_4 π Z H).subschemeι) W =
        idealSchemeIdealDef_4 (idealIdealSchemeDef_4 q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (idealIdealSchemeDef_4 π Z H).subscheme :=
    schemes_curves_prop_of_ideal_scheme_lem_434 _
  have := schemes_curves_prop_of_ideal_scheme_lem_256 π Z D
  have := schemes_curves_prop_of_ideal_scheme_lem_256 q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have h_step_hyp_7190 : (Z.comap H.subschemeι).comap q
      = (Z.comap π).comap (idealIdealSchemeDef_4 π Z H).subschemeι := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]
  have h_step_hyp_35314 : ∀ z : X₁, z ∈ (π ⁻¹ᵁ Z.support.compl) → π.base z ∉ Z.support := fun z hz => hz
  have h_step_hyp_818 : ∀ z : (idealIdealSchemeDef_4 π Z H).subscheme,
      z ∈ ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) →
        q.base z ∉ (Z.comap H.subschemeι).support := by
    intro z hz hmem
    have h1 : z ∈ ((Z.comap H.subschemeι).comap q).support := by
      rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
      exact hmem
    rw [h_step_hyp_7190, AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    have h2 : (idealIdealSchemeDef_4 π Z H).subschemeι.base z ∈ (Z.comap π).support := h1
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h2
    have h3 : π.base ((idealIdealSchemeDef_4 π Z H).subschemeι.base z) ∈ Z.support := h2
    have hz' : π.base ((idealIdealSchemeDef_4 π Z H).subschemeι.base z) ∉ Z.support := hz
    exact hz' h3
  refine ⟨(idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl), hx, ?_⟩
  rw [schemes_curves_eq_of_ideal_scheme_lem_1102 (idealIdealSchemeDef_4 π Z H).subschemeι
      (idealIdealSchemeDef_4 π Z D) (π ⁻¹ᵁ Z.support.compl)
      ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    schemes_curves_eq_of_ideal_supp_lem π Z D _ h_step_hyp_35314,
    ← schemes_curves_eq_of_ideal_scheme_lem_1102 (idealIdealSchemeDef_4 π Z H).subschemeι
      (D.comap π) (π ⁻¹ᵁ Z.support.compl)
      ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    schemes_curves_eq_of_ideal_supp_lem q (Z.comap H.subschemeι)
      (D.comap H.subschemeι) _ h_step_hyp_818,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]

private theorem schemes_curves_prop_of_ideal_scheme_lem_466 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} [IsLocallyNoetherian X₁]
    {U : X.Opens} {m : ℕ} {c : SchemesCurvesNs632 p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : SchemesCurvesNs294 π c S s) (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain)
    (Z H : X.IdealSheafData) (hs : s ∈ S) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (a : Fin m) (ha : a ∈ S) (convex_measure_prop_lem_1812 : a ≠ s) (hH : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {a})
    (D : X.IdealSheafData)
    (h_le_hyp_4568 : idealSchemeIdealDef_4 D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {b})
    (q : (idealIdealSchemeDef_4 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π) :
    idealSchemeIdealDef_4 ((idealIdealSchemeDef_4 π Z D).comap (idealIdealSchemeDef_4 π Z H).subschemeι)
        ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) =
      idealSchemeIdealDef_4 (idealIdealSchemeDef_4 q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) := by
  have : IsLocallyNoetherian (idealIdealSchemeDef_4 π Z H).subscheme :=
    schemes_curves_prop_of_ideal_scheme_lem_434 _
  have := schemes_curves_prop_of_ideal_scheme_lem_256 π Z D
  have := schemes_curves_prop_of_ideal_scheme_lem_256 π Z H
  have := schemes_curves_prop_of_ideal_scheme_lem_256 q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have hsa : s ∉ ({a} : Finset (Fin m)) := by
    simp only [Finset.mem_singleton]
    exact fun h => convex_measure_prop_lem_1812 h.symm
  obtain ⟨s', hs'⟩ := card_eq_lem_482 m ({a} : Finset (Fin m)) hsa
  have h_mem_hyp_3792 : s' ∈ cardDef_62 m S a := schemes_curves_mem_of_card_lem m S a hs hs'
  have hZ' : idealSchemeIdealDef_4 (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
      = (c.cardIdealDef hU H {a} hH).mvpolyPolyIdealDef_54 (cardDef_62 m S a) :=
    schemes_curves_eq_of_ideal_lem_326 c hU Z H S a IsConvexMeasureExistsPred82 hH
  have hFa : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {a} :=
    B.schemes_curves_eq_of_ideal_lem_92 Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH
  have h_step_hyp_47898 : (B.idealCardDef_2 hU hB Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH s' hs' q hq).artin_galois_eq_lem_7100.map
      = (B.artin_galois_eq_lem_7100.cardIdealDef hB (idealIdealSchemeDef_4 π Z H) {a} hFa).map :=
    B.schemes_curves_prop_of_ideal_card_lem_6 hU hB Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH s' hs' q hq
  rcases h_le_hyp_4568 with h_step_hyp_874 | ⟨b, hba, h_step_hyp_52604⟩
  · have hL : idealSchemeIdealDef_4 ((idealIdealSchemeDef_4 π Z D).comap (idealIdealSchemeDef_4 π Z H).subschemeι)
        ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ :=
      schemes_curves_eq_of_ideal_scheme_lem_526 (idealIdealSchemeDef_4 π Z H) B.domain
        (idealIdealSchemeDef_4 π Z D) (B.schemes_curves_eq_of_ideal_lem_508 Z D h_step_hyp_874)
    have hR : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
      have h := (B.idealCardDef_2 hU hB Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH s'
          hs' q hq).schemes_curves_eq_of_ideal_lem_508 (Z.comap H.subschemeι)
          (D.comap H.subschemeι) (schemes_curves_eq_of_ideal_scheme_lem_526 H U D h_step_hyp_874)
      exact h
    rw [hL, hR]
  · have hb : b ∉ ({a} : Finset (Fin m)) := by
      simp only [Finset.mem_singleton]
      exact hba
    obtain ⟨b', hb'⟩ := card_eq_lem_482 m ({a} : Finset (Fin m)) hb
    have h_step_hyp_34684 : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {cardDef_80 m {a} b'} := by
      rw [hb']
      exact h_step_hyp_52604
    have h_step_hyp_34740 : idealSchemeIdealDef_4 (D.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
        = (c.cardIdealDef hU H {a} hH).mvpolyPolyIdealDef_54 {b'} :=
      SchemesCurvesNs632.schemes_curves_eq_of_ideal_card_lem_6 c hU H {a} hH b' D h_step_hyp_34684
    have hiff : (b = s) ↔ (b' = s') := by
      constructor
      · intro h
        apply (cardDef_80 m ({a} : Finset (Fin m))).injective
        rw [hb', hs', h]
      · intro h
        rw [← hb', ← hs', h]
    by_cases hbs : b = s
    · have hL : idealSchemeIdealDef_4 ((idealIdealSchemeDef_4 π Z D).comap (idealIdealSchemeDef_4 π Z H).subschemeι)
          ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        refine schemes_curves_eq_of_ideal_scheme_lem_526 (idealIdealSchemeDef_4 π Z H) B.domain
          (idealIdealSchemeDef_4 π Z D) ?_
        rw [B.schemes_curves_eq_of_ideal_lem_444 Z D hs IsConvexMeasureExistsPred82 b h_step_hyp_52604, if_pos hbs]
      have hR : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        have h := (B.idealCardDef_2 hU hB Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH s'
            hs' q hq).schemes_curves_eq_of_ideal_lem_444 (Z.comap H.subschemeι)
            (D.comap H.subschemeι) h_mem_hyp_3792 hZ' b' h_step_hyp_34740
        rw [if_pos (hiff.mp hbs)] at h
        exact h
      rw [hL, hR]
    · have hL : idealSchemeIdealDef_4 ((idealIdealSchemeDef_4 π Z D).comap (idealIdealSchemeDef_4 π Z H).subschemeι)
          ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.artin_galois_eq_lem_7100.cardIdealDef hB (idealIdealSchemeDef_4 π Z H) {a} hFa).mvpolyPolyIdealDef_54 {b'} := by
        refine SchemesCurvesNs632.schemes_curves_eq_of_ideal_card_lem_6 B.artin_galois_eq_lem_7100 hB
          (idealIdealSchemeDef_4 π Z H) {a} hFa b' (idealIdealSchemeDef_4 π Z D) ?_
        rw [B.schemes_curves_eq_of_ideal_lem_444 Z D hs IsConvexMeasureExistsPred82 b h_step_hyp_52604, if_neg hbs, hb']
      have hR : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.idealCardDef_2 hU hB Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH s'
              hs' q hq).artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {b'} := by
        have h := (B.idealCardDef_2 hU hB Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH s'
            hs' q hq).schemes_curves_eq_of_ideal_lem_444 (Z.comap H.subschemeι)
            (D.comap H.subschemeι) h_mem_hyp_3792 hZ' b' h_step_hyp_34740
        rw [if_neg (fun hxx => hbs (hiff.mpr hxx))] at h
        exact h
      rw [hL, hR]
      exact schemes_curves_eq_of_scheme_lem_970
        (B.artin_galois_eq_lem_7100.cardIdealDef hB (idealIdealSchemeDef_4 π Z H) {a} hFa)
        (B.idealCardDef_2 hU hB Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH s' hs' q hq).artin_galois_eq_lem_7100
        h_step_hyp_47898.symm {b'}

private theorem schemes_curves_prop_of_ideal_scheme_lem_54 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (hπ : SchemesCurvesNs742 π Z)
    (q : (idealIdealSchemeDef_4 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ} (c : SchemesCurvesNs632 p U m)
    {S : Finset (Fin m)} (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) {a : Fin m} (ha : a ∈ S)
    (hH : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {a})
    (h_le_hyp_4568 : idealSchemeIdealDef_4 D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {b})
    (x : (idealIdealSchemeDef_4 π Z H).subscheme)
    (hxU : (idealIdealSchemeDef_4 π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) :
    ∃ W : (idealIdealSchemeDef_4 π Z H).subscheme.Opens, x ∈ W ∧
      idealSchemeIdealDef_4 ((idealIdealSchemeDef_4 π Z D).comap (idealIdealSchemeDef_4 π Z H).subschemeι) W =
        idealSchemeIdealDef_4 (idealIdealSchemeDef_4 q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (idealIdealSchemeDef_4 π Z H).subscheme :=
    schemes_curves_prop_of_ideal_scheme_lem_434 _
  have := schemes_curves_prop_of_ideal_scheme_lem_256 π Z H
  obtain ⟨s, hs, hmem⟩ := schemes_curves_exists_of_ideal_scheme_lem_2 π c S hπ IsConvexMeasureExistsPred82
    ((idealIdealSchemeDef_4 π Z H).subschemeι.base x) hxU
  have convex_measure_prop_lem_1812 : a ≠ s := by
    intro h_step_hyp_18530
    have h_lt_hyp_1960 : idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {s} := by rw [hH, h_step_hyp_18530]
    have hbot := (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).schemes_curves_eq_of_ideal_lem_74
      Z H hs IsConvexMeasureExistsPred82 h_lt_hyp_1960
    have hx0 : x ∈ (idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ
        (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).domain := hmem
    rw [hbot] at hx0
    exact hx0
  obtain ⟨V, h_step_hyp_33630, h_step_hyp_28078, hxV⟩ :=
    (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).schemes_curves_le_lem_66
      ((idealIdealSchemeDef_4 π Z H).subschemeι.base x) hmem
  refine ⟨(idealIdealSchemeDef_4 π Z H).subschemeι ⁻¹ᵁ V, hxV, ?_⟩
  exact schemes_curves_prop_of_ideal_scheme_lem_466 ((idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).submoduleSubmoduleDef V h_step_hyp_33630)
    hU h_step_hyp_28078 Z H hs IsConvexMeasureExistsPred82 a ha convex_measure_prop_lem_1812 hH D h_le_hyp_4568 q hq

theorem schemes_curves_eq_of_ideal_scheme_lem_478 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z (H :: E)) (h_mem_hyp_2262 : H ≤ Z) (hπ : SchemesCurvesNs742 π Z)
    (q : (idealIdealSchemeDef_4 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (idealIdealSchemeDef_4 π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (idealIdealSchemeDef_4 π Z D).comap (idealIdealSchemeDef_4 π Z H).subschemeι =
      idealIdealSchemeDef_4 q (Z.comap H.subschemeι) (D.comap H.subschemeι) := by
  refine schemes_curves_eq_of_ideal_scheme_lem_168 _ _ (fun x => ?_)
  by_cases hx : π.base ((idealIdealSchemeDef_4 π Z H).subschemeι.base x) ∈ Z.support
  · obtain ⟨U, hyU, hU, m, c, S, hZc, h_mem_hyp_3830⟩ :=
      schemes_curves_eq_of_ideal_supp_lem_4 p Z H E h_step_hyp_59650 D hD
        (π.base ((idealIdealSchemeDef_4 π Z H).subschemeι.base x)) hx
    rcases h_mem_hyp_3830 with h_step_hyp_55760 | ⟨a, hH, h_le_hyp_4568⟩
    · exact (schemes_curves_not_of_ideal_scheme_lem π Z H hπ c hZc h_step_hyp_55760 x hyU).elim
    · exact schemes_curves_prop_of_ideal_scheme_lem_54 π Z H hπ q hq D hU c hZc
        (schemes_curves_mem_of_ideal_supp_lem_6 hU c Z H S a h_mem_hyp_2262 hH hZc
          (π.base ((idealIdealSchemeDef_4 π Z H).subschemeι.base x)) hyU hx) hH h_le_hyp_4568 x hyU
  · exact schemes_curves_mem_of_ideal_supp_lem_16 π Z H q hq D x hx

theorem schemes_curves_eq_of_ideal_scheme_lem_464 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z (H :: E)) (h_mem_hyp_2262 : H ≤ Z) (hπ : SchemesCurvesNs742 π Z)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (idealIdealSchemeDef_4 π Z D).comap (idealIdealSchemeDef_4 π Z H).subschemeι =
      idealIdealSchemeDef_4 (idealSchemeDef_38 π Z H) (Z.comap H.subschemeι) (D.comap H.subschemeι) :=
  schemes_curves_eq_of_ideal_scheme_lem_478 p π Z H E h_step_hyp_59650 h_mem_hyp_2262 hπ
    (idealSchemeDef_38 π Z H) (schemes_curves_eq_of_ideal_scheme_lem_574 π Z H) D hD

end SchemesCurvesNs936

end
