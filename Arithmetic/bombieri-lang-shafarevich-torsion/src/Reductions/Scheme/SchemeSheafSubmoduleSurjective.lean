import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetDefs2
import Reductions.Scheme.SchemeSheafIdealMem2
import Reductions.Scheme.SchemeSheafIdealEq9
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafIdeal23
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem aux_surjective_lem_8 {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective (CommRingCat.Hom.hom e.inv) := by
  intro a
  refine ⟨CommRingCat.Hom.hom e.hom a, ?_⟩
  simp

private theorem surjective_of_scheme_sheaf_lem {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) :
    Function.Surjective (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) := by
  rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.coe_comp]
  exact (aux_surjective_lem_8 (I.subschemeObjIso U)).comp Ideal.Quotient.mk_surjective

theorem of_scheme_sheaf_lem_210 {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (I : Y.IdealSheafData) : IsLocallyNoetherian I.subscheme := by
  refine isLocallyNoetherian_of_affine_cover
    (S := fun U : Y.affineOpens =>
      (⟨I.subschemeι ⁻¹ᵁ (U : Y.Opens), of_scheme_sheaf_lem_20 I U.2⟩ :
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
    exact isNoetherianRing_of_surjective _ _ _ (surjective_of_scheme_sheaf_lem I U)

theorem of_scheme_sheaf_lem_238 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    (U : Y.Opens) (x : Y) (hx : x ∈ U) (h : schemeSheafComapDef_13 D U = ⊤) : x ∉ D.support :=
  Scheme.IdealSheafData.of_sheaf_comap_lem_4 D h hx

private theorem eq_of_ideal_lem_37 {R S : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ R)
    (hfg : f ≫ g = 𝟙 R) {I J : Ideal R}
    (hIJ : Ideal.map (CommRingCat.Hom.hom f) I = Ideal.map (CommRingCat.Hom.hom f) J) : I = J := by
  have key : ∀ K : Ideal R,
      Ideal.map (CommRingCat.Hom.hom g) (Ideal.map (CommRingCat.Hom.hom f) K) = K := by
    intro K
    rw [Ideal.map_map, ← CommRingCat.hom_comp, hfg, CommRingCat.hom_id, Ideal.map_id]
  rw [← key I, hIJ, key J]

private theorem eq_of_scheme_lem_184 {Y : Scheme.{u}} {P : (Y.Opens)ᵒᵖ} (f : P ⟶ P) :
    Y.presheaf.map f = 𝟙 (Y.presheaf.obj P) := by
  have hf : f = 𝟙 P := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hf, CategoryTheory.Functor.map_id]

private theorem eq_of_scheme_lem_189 {Y : Scheme.{u}} {P Q R : (Y.Opens)ᵒᵖ}
    (f : P ⟶ Q) (g : Q ⟶ R) (h : R ⟶ P) :
    (Y.presheaf.map f ≫ Y.presheaf.map g) ≫ Y.presheaf.map h = 𝟙 (Y.presheaf.obj P) := by
  rw [← Y.presheaf.map_comp, ← Y.presheaf.map_comp]
  exact eq_of_scheme_lem_184 _

theorem eq_of_scheme_sheaf_lem_309 {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (V : Y.affineOpens) (h : schemeSheafComapDef_13 A (V : Y.Opens) = schemeSheafComapDef_13 B (V : Y.Opens)) :
    A.ideal V = B.ideal V := by
  have : IsAffine (Scheme.Opens.toScheme (V : Y.Opens)) := V.2
  have e : (⊤ : (Scheme.Opens.toScheme (V : Y.Opens)).Opens) ≤
      Scheme.Opens.ι (V : Y.Opens) ⁻¹ᵁ (V : Y.Opens) := by
    intro x _
    exact x.2
  have h' : A.comap (Scheme.Opens.ι (V : Y.Opens)) = B.comap (Scheme.Opens.ι (V : Y.Opens)) := by
    simpa only [comap_eq_of_scheme_sheaf_lem_196] using h
  have hA := AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 A
    (Scheme.Opens.ι (V : Y.Opens)) V ⟨⊤, isAffineOpen_top _⟩ e
  have hB := AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 B
    (Scheme.Opens.ι (V : Y.Opens)) V ⟨⊤, isAffineOpen_top _⟩ e
  rw [h'] at hA
  refine (eq_of_ideal_lem_37
    (Scheme.Hom.appLE (Scheme.Opens.ι (V : Y.Opens)) (V : Y.Opens) ⊤ e)
    (Scheme.Opens.topIso (V : Y.Opens)).hom ?_ (hB.symm.trans hA)).symm
  simp [AlgebraicGeometry.Scheme.Hom.appLE]
  exact eq_of_scheme_lem_189 _ _ _

private def idealDef_86 {R : Type*} [CommRing R] (J : Ideal R) (x : R) : Ideal R where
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

private theorem iff_of_ideal_lem_32 {R : Type*} [CommRing R] (J : Ideal R) (x r : R) :
    r ∈ idealDef_86 J x ↔ r * x ∈ J := Iff.rfl

private theorem mem_of_ideal_localization_lem_2 {R S : Type*} [CommRing R] [CommRing S]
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

private theorem le_of_scheme_sheaf_lem_54 {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, schemeSheafComapDef_13 A (U i) = schemeSheafComapDef_13 B (U i))
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := by
  intro x hx
  have hV : IsAffineOpen (V : Y.Opens) := V.2
  obtain ⟨T, hT⟩ :
      ∃ T : Ideal ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens))),
        ∀ r, r ∈ T ↔ r * x ∈ B.ideal V :=
    ⟨idealDef_86 (B.ideal V) x, iff_of_ideal_lem_32 (B.ideal V) x⟩
  have hcover : (V : Y.Opens) ≤
      ⨆ g : (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))),
        Y.basicOpen (g : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) := by
    intro y hy
    have hy' : y ∈ (⨆ i, U i) := by rw [hU]; trivial
    obtain ⟨i, hyi⟩ := Opens.mem_iSup.mp hy'
    obtain ⟨f, h_step_48416, hyf⟩ := hV.exists_basicOpen_le (⟨y, hyi⟩ : ↥(U i)) hy
    have hAB : A.ideal (Y.affineBasicOpen f) = B.ideal (Y.affineBasicOpen f) :=
      eq_of_scheme_sheaf_lem_309 A B (Y.affineBasicOpen f)
        (eq_of_scheme_sheaf_lem_325 h_step_48416 (h i))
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
    obtain ⟨n, hn⟩ := mem_of_ideal_localization_lem_2 f (B.ideal V) x hmem
    have h_step_3337 : f ^ (n + 1) ∈ T := by
      have hmul : f ^ (n + 1) * x ∈ B.ideal V := by
        have hfx : f ^ (n + 1) * x = f * (f ^ n * x) := by ring
        rw [hfx]
        exact Ideal.mul_mem_left _ _ hn
      exact (hT _).mpr hmul
    have hyg : y ∈ Y.basicOpen (f ^ (n + 1)) := by
      rw [AlgebraicGeometry.Scheme.basicOpen_pow]
      · exact hyf
      · exact Nat.succ_pos n
    exact Opens.mem_iSup.mpr ⟨⟨f ^ (n + 1), h_step_3337⟩, hyg⟩
  have h_step_26873 : Ideal.span (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) = ⊤ :=
    hV.self_le_iSup_basicOpen_iff.mp hcover
  have h_step_30381 : T = ⊤ := by
    rw [← Ideal.span_eq T, h_step_26873]
  have h1 : (1 : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) ∈ T := by
    rw [h_step_30381]; exact Submodule.mem_top
  have h2 := (hT 1).mp h1
  rwa [one_mul] at h2

theorem eq_of_scheme_sheaf_lem_46 {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, schemeSheafComapDef_13 A (U i) = schemeSheafComapDef_13 B (U i)) : A = B :=
  AlgebraicGeometry.Scheme.IdealSheafData.ext
    (funext fun V =>
      le_antisymm (le_of_scheme_sheaf_lem_54 A B U hU h V)
        (le_of_scheme_sheaf_lem_54 B A U hU (fun i => (h i).symm) V))

theorem eq_of_scheme_sheaf_lem_58 {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (h : ∀ x : Y, ∃ U : Y.Opens, x ∈ U ∧ schemeSheafComapDef_13 A U = schemeSheafComapDef_13 B U) : A = B := by
  choose U hxU hAB using h
  refine eq_of_scheme_sheaf_lem_46 A B U ?_ hAB
  ext x
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  exact Opens.mem_iSup.mpr ⟨x, hxU x⟩

private theorem eq_zero_of_scheme_sheaf_lem_5 {Y : Scheme.{u}} (I : Y.IdealSheafData)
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

private theorem eq_of_scheme_sheaf_lem_110 {Y : Scheme.{u}} (I : Y.IdealSheafData)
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

theorem mem_of_scheme_sheaf_lem_10 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (hU : IsAffineOpen U)
    (c : AuxNs4495 p U m) (Z H : X.IdealSheafData) (S : Finset (Fin m)) (a : Fin m)
    (h_step_29535 : H ≤ Z) (hH : schemeSheafComapDef_13 H U = c.finsetDef_119 {a})
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (x : X) (hxU : x ∈ U) (h_step_48475 : x ∈ Z.support) : a ∈ S := by
  by_contra ha
  obtain ⟨i, hi⟩ := card_eq_of_finset_lem_15 m S ha
  have h_step_54494 := c.ideal_eq_of_sheaf_finset_lem hU H {a} hH
  have h_step_34674 : c.aux_sym_271 a ∈ H.ideal ⟨U, hU⟩ := by
    rw [h_step_54494]
    refine Ideal.subset_span ⟨a, ?_, rfl⟩
    simp
  have hmem : c.aux_sym_271 a ∈ Z.ideal ⟨U, hU⟩ := h_step_29535 ⟨U, hU⟩ h_step_34674
  have hV : IsAffineOpen ((Opens.map Z.subschemeι.base).obj U) :=
    of_scheme_sheaf_lem_20 Z hU
  have h_step_40667 : (c.sheafFinsetCardDef_2 hU Z S aux_sym_5944).aux_sym_271 i = 0 := by
    rw [AuxNs4495.of_sheaf_finset_lem_2, hi]
    exact eq_zero_of_scheme_sheaf_lem_5 Z ⟨U, hU⟩ _ _ hmem
  have hnz := aux_mem_lem_652 hV (c.sheafFinsetCardDef_2 hU Z S aux_sym_5944) i
  have h1 := (mem_nonZeroDivisors_iff.mp hnz).1 1 (by rw [h_step_40667, zero_mul])
  have htop : Z.ideal ⟨U, hU⟩ = ⊤ := eq_of_scheme_sheaf_lem_110 Z ⟨U, hU⟩ h1
  exact of_scheme_sheaf_lem_238 Z U x hxU
    ((Scheme.IdealSheafData.comap_iff_of_scheme_sheaf_lem_7 Z hU).mpr htop) h_step_48475

private theorem eq_of_scheme_sheaf_lem_3 {X X₁ S : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (H : X.IdealSheafData)
    (aux_sym_5181 : j.ker = H) :
    ∃ q : (schemeSheafDef_9 π Z H).subscheme ⟶ S,
      q ≫ j = (schemeSheafDef_9 π Z H).subschemeι ≫ π := by
  subst aux_sym_5181
  exact eq_of_scheme_sheaf_lem_18 j π Z

theorem eq_of_scheme_sheaf_lem_39 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    ∃ q : (schemeSheafDef_9 π Z H).subscheme ⟶ H.subscheme,
      q ≫ H.subschemeι = (schemeSheafDef_9 π Z H).subschemeι ≫ π :=
  eq_of_scheme_sheaf_lem_3 π Z H.subschemeι H
    (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι H)

def schemeSheafDef_25 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    (schemeSheafDef_9 π Z H).subscheme ⟶ H.subscheme :=
  (eq_of_scheme_sheaf_lem_39 π Z H).choose

theorem eq_of_scheme_sheaf_lem_196 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    schemeSheafDef_25 π Z H ≫ H.subschemeι = (schemeSheafDef_9 π Z H).subschemeι ≫ π :=
  (eq_of_scheme_sheaf_lem_39 π Z H).choose_spec

private theorem comap_of_scheme_sheaf_lem_60 {X X₁ S : Scheme.{u}} [IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (H : X.IdealSheafData) (aux_sym_5181 : j.ker = H)
    (hπ : AuxNs5124 π Z) (q : (schemeSheafDef_9 π Z H).subscheme ⟶ S)
    (hq : q ≫ j = (schemeSheafDef_9 π Z H).subschemeι ≫ π) :
    AuxNs5124 q (Z.comap j) := by
  subst aux_sym_5181
  have h2 : q ≫ j = schemeSheafDef j π Z ≫ j := by
    rw [hq, eq_of_scheme_sheaf_lem_203]
  have h_step_55426 : q = schemeSheafDef j π Z := (cancel_mono j).mp h2
  rw [h_step_55426]
  exact comap_of_scheme_sheaf_lem_114 j π Z hπ

theorem comap_of_scheme_sheaf_lem_68 {X X₁ : Scheme.{u}} [IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z H : X.IdealSheafData) (hπ : AuxNs5124 π Z) :
    AuxNs5124 (schemeSheafDef_25 π Z H) (Z.comap H.subschemeι) :=
  comap_of_scheme_sheaf_lem_60 π Z H.subschemeι H
    (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι H) hπ
    (schemeSheafDef_25 π Z H) (eq_of_scheme_sheaf_lem_196 π Z H)

theorem eq_of_scheme_sheaf_lem_373 {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A = B) :
    ∃ e : A.subscheme ≅ B.subscheme, e.hom ≫ B.subschemeι = A.subschemeι := by
  subst h
  exact ⟨Iso.refl _, by rw [Iso.refl_hom, Category.id_comp]⟩

private theorem mem_of_scheme_sheaf_lem_35 {X : Scheme.{u}} (I : X.IdealSheafData)
    (x : I.subscheme) : I.subschemeι.base x ∈ (I.support : Set X) := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact Set.mem_range_self x

private theorem eq_of_scheme_finset_lem_4 {X : Scheme.{u}} {k : Type u} [Field k]
    {p₁ p₂ : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c₁ : AuxNs4495 p₁ U m) (c₂ : AuxNs4495 p₂ U m) (h : c₁.map = c₂.map) (T : Finset (Fin m)) :
    c₁.finsetDef_119 T = c₂.finsetDef_119 T := by
  rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, AuxNs4495.comap_eq_of_scheme_finset_lem_2]
  exact congrArg (fun f => (schemeSheafIdealDef k m T).comap f) h

private theorem finset_ne_of_scheme_sheaf_lem {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_step_52795 : AuxNs3933 p Z (H :: E)) (D : X.IdealSheafData) (hD : D ∈ E) (y : X)
    (hy : y ∈ Z.support) :
    ∃ (U : X.Opens) (_ : y ∈ U) (_ : IsAffineOpen U) (m : ℕ) (c : AuxNs4495 p U m)
      (S : Finset (Fin m)) (_ : schemeSheafComapDef_13 Z U = c.finsetDef_119 S),
      schemeSheafComapDef_13 H U = ⊤ ∨ ∃ a : Fin m, schemeSheafComapDef_13 H U = c.finsetDef_119 {a} ∧
        (schemeSheafComapDef_13 D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ schemeSheafComapDef_13 D U = c.finsetDef_119 {b}) := by
  obtain ⟨U, hyU, m, c, aux_sym_7835, S, hinj, hnone, hsome, aux_sym_5944⟩ := h_step_52795 y hy
  obtain ⟨i, hi, h_step_53596⟩ : ∃ (i : ℕ) (h : i < E.length), E[i] = D := List.mem_iff_getElem.mp hD
  have h_step_14694 : 0 < (H :: E).length := by rw [List.length_cons]; omega
  have h_step_47778 : i + 1 < (H :: E).length := by rw [List.length_cons]; omega
  have h_step_8519 : ∀ t : Fin m, aux_sym_7835 0 = some t → schemeSheafComapDef_13 H U = c.finsetDef_119 {t} := by
    intro t ht
    have h := hsome 0 h_step_14694 t ht
    rw [List.getElem_cons_zero] at h
    exact h
  have h_step_38948 : aux_sym_7835 0 = none → schemeSheafComapDef_13 H U = ⊤ := by
    intro ht
    have h := hnone 0 h_step_14694 ht
    rw [List.getElem_cons_zero] at h
    exact h
  have hD0 : ∀ t : Fin m, aux_sym_7835 (i + 1) = some t → schemeSheafComapDef_13 D U = c.finsetDef_119 {t} := by
    intro t ht
    have h := hsome (i + 1) h_step_47778 t ht
    simp only [List.getElem_cons_succ] at h
    rw [h_step_53596] at h
    exact h
  have h_step_30864 : aux_sym_7835 (i + 1) = none → schemeSheafComapDef_13 D U = ⊤ := by
    intro ht
    have h := hnone (i + 1) h_step_47778 ht
    simp only [List.getElem_cons_succ] at h
    rw [h_step_53596] at h
    exact h
  obtain ⟨V, h_step_24819, hyV, h_step_29619⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hyU
  refine ⟨V, hyV, h_step_24819, m, c.aux_decl_105 h_step_29619, S,
    eq_of_sheaf_finset_lem_3 h_step_29619 c Z S aux_sym_5944, ?_⟩
  cases h0 : aux_sym_7835 0 with
  | none => exact Or.inl (eq_of_scheme_sheaf_lem_278 H h_step_29619 (h_step_38948 h0))
  | some t =>
      refine Or.inr ⟨t, eq_of_sheaf_finset_lem_3 h_step_29619 c H {t} (h_step_8519 t h0), ?_⟩
      cases h1 : aux_sym_7835 (i + 1) with
      | none => exact Or.inl (eq_of_scheme_sheaf_lem_278 D h_step_29619 (h_step_30864 h1))
      | some t' =>
          refine Or.inr ⟨t', ?_, eq_of_sheaf_finset_lem_3 h_step_29619 c D {t'} (hD0 t' h1)⟩
          intro h_step_36891
          subst h_step_36891
          have hz := hinj 0 h_step_14694 (i + 1) h_step_47778 t' h0 h1
          omega

private theorem of_scheme_sheaf_lem_83 {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X)
    (Z H : X.IdealSheafData) (hπ : AuxNs5124 π Z)
    {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m) {S : Finset (Fin m)}
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (h_step_49384 : schemeSheafComapDef_13 H U = ⊤)
    (x : (schemeSheafDef_9 π Z H).subscheme)
    (hxU : (schemeSheafDef_9 π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) : False := by
  obtain ⟨s, hs, hmem⟩ := mem_of_scheme_sheaf_lem_11 π c S hπ aux_sym_5944
    ((schemeSheafDef_9 π Z H).subschemeι.base x) hxU
  have htop : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H)
      (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).domain = ⊤ :=
    (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).eq_of_sheaf_lem_60 Z H h_step_49384
  exact of_scheme_sheaf_lem_238 (schemeSheafDef_9 π Z H)
    (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).domain
    ((schemeSheafDef_9 π Z H).subschemeι.base x) hmem htop
    (mem_of_scheme_sheaf_lem_35 (schemeSheafDef_9 π Z H) x)

private theorem comap_mem_of_scheme_sheaf_lem_7 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData)
    (q : (schemeSheafDef_9 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (schemeSheafDef_9 π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (x : (schemeSheafDef_9 π Z H).subscheme)
    (hx : π.base ((schemeSheafDef_9 π Z H).subschemeι.base x) ∉ Z.support) :
    ∃ W : (schemeSheafDef_9 π Z H).subscheme.Opens, x ∈ W ∧
      schemeSheafComapDef_13 ((schemeSheafDef_9 π Z D).comap (schemeSheafDef_9 π Z H).subschemeι) W =
        schemeSheafComapDef_13 (schemeSheafDef_9 q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (schemeSheafDef_9 π Z H).subscheme :=
    of_scheme_sheaf_lem_210 _
  have := of_scheme_sheaf_lem_135 π Z D
  have := of_scheme_sheaf_lem_135 q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have h_step_6303 : (Z.comap H.subschemeι).comap q
      = (Z.comap π).comap (schemeSheafDef_9 π Z H).subschemeι := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]
  have h_step_31131 : ∀ z : X₁, z ∈ (π ⁻¹ᵁ Z.support.compl) → π.base z ∉ Z.support := fun z hz => hz
  have h_step_676 : ∀ z : (schemeSheafDef_9 π Z H).subscheme,
      z ∈ ((schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) →
        q.base z ∉ (Z.comap H.subschemeι).support := by
    intro z hz hmem
    have h1 : z ∈ ((Z.comap H.subschemeι).comap q).support := by
      rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
      exact hmem
    rw [h_step_6303, AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    have h2 : (schemeSheafDef_9 π Z H).subschemeι.base z ∈ (Z.comap π).support := h1
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h2
    have h3 : π.base ((schemeSheafDef_9 π Z H).subschemeι.base z) ∈ Z.support := h2
    have hz' : π.base ((schemeSheafDef_9 π Z H).subschemeι.base z) ∉ Z.support := hz
    exact hz' h3
  refine ⟨(schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl), hx, ?_⟩
  rw [comap_eq_of_scheme_sheaf_lem_215 (schemeSheafDef_9 π Z H).subschemeι
      (schemeSheafDef_9 π Z D) (π ⁻¹ᵁ Z.support.compl)
      ((schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    comap_eq_of_scheme_sheaf_lem_9 π Z D _ h_step_31131,
    ← comap_eq_of_scheme_sheaf_lem_215 (schemeSheafDef_9 π Z H).subschemeι
      (D.comap π) (π ⁻¹ᵁ Z.support.compl)
      ((schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    comap_eq_of_scheme_sheaf_lem_9 q (Z.comap H.subschemeι)
      (D.comap H.subschemeι) _ h_step_676,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]

private theorem comap_of_scheme_sheaf_lem_88 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} [IsLocallyNoetherian X₁]
    {U : X.Opens} {m : ℕ} {c : AuxNs4495 p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : AuxNs2135 π c S s) (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain)
    (Z H : X.IdealSheafData) (hs : s ∈ S) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (a : Fin m) (ha : a ∈ S) (aux_sym_10975 : a ≠ s) (hH : schemeSheafComapDef_13 H U = c.finsetDef_119 {a})
    (D : X.IdealSheafData)
    (h_step_16601 : schemeSheafComapDef_13 D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ schemeSheafComapDef_13 D U = c.finsetDef_119 {b})
    (q : (schemeSheafDef_9 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (schemeSheafDef_9 π Z H).subschemeι ≫ π) :
    schemeSheafComapDef_13 ((schemeSheafDef_9 π Z D).comap (schemeSheafDef_9 π Z H).subschemeι)
        ((schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ B.domain) =
      schemeSheafComapDef_13 (schemeSheafDef_9 q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ B.domain) := by
  have : IsLocallyNoetherian (schemeSheafDef_9 π Z H).subscheme :=
    of_scheme_sheaf_lem_210 _
  have := of_scheme_sheaf_lem_135 π Z D
  have := of_scheme_sheaf_lem_135 π Z H
  have := of_scheme_sheaf_lem_135 q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have hsa : s ∉ ({a} : Finset (Fin m)) := by
    simp only [Finset.mem_singleton]
    exact fun h => aux_sym_10975 h.symm
  obtain ⟨s', hs'⟩ := card_eq_of_finset_lem_15 m ({a} : Finset (Fin m)) hsa
  have h_step_48698 : s' ∈ finsetCardDef_43 m S a := mem_of_finset_card_lem_4 m S a hs hs'
  have hZ' : schemeSheafComapDef_13 (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
      = (c.sheafFinsetCardDef_2 hU H {a} hH).finsetDef_119 (finsetCardDef_43 m S a) :=
    comap_of_sheaf_finset_lem c hU Z H S a aux_sym_5944 hH
  have hFa : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) B.domain = B.aux_sym_7565.finsetDef_119 {a} :=
    B.eq_of_sheaf_lem_14 Z H hs aux_sym_5944 a ha aux_sym_10975 hH
  have h_step_42371 : (B.sheafFinsetCardDef hU hB Z H hs aux_sym_5944 a ha aux_sym_10975 hH s' hs' q hq).aux_sym_7565.map
      = (B.aux_sym_7565.sheafFinsetCardDef_2 hB (schemeSheafDef_9 π Z H) {a} hFa).map :=
    B.of_sheaf_finset_lem_5 hU hB Z H hs aux_sym_5944 a ha aux_sym_10975 hH s' hs' q hq
  rcases h_step_16601 with h_step_720 | ⟨b, hba, h_step_46571⟩
  · have hL : schemeSheafComapDef_13 ((schemeSheafDef_9 π Z D).comap (schemeSheafDef_9 π Z H).subschemeι)
        ((schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ :=
      comap_eq_of_scheme_sheaf_lem_105 (schemeSheafDef_9 π Z H) B.domain
        (schemeSheafDef_9 π Z D) (B.eq_of_sheaf_lem_60 Z D h_step_720)
    have hR : schemeSheafComapDef_13 (schemeSheafDef_9 q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
      have h := (B.sheafFinsetCardDef hU hB Z H hs aux_sym_5944 a ha aux_sym_10975 hH s'
          hs' q hq).eq_of_sheaf_lem_60 (Z.comap H.subschemeι)
          (D.comap H.subschemeι) (comap_eq_of_scheme_sheaf_lem_105 H U D h_step_720)
      exact h
    rw [hL, hR]
  · have hb : b ∉ ({a} : Finset (Fin m)) := by
      simp only [Finset.mem_singleton]
      exact hba
    obtain ⟨b', hb'⟩ := card_eq_of_finset_lem_15 m ({a} : Finset (Fin m)) hb
    have h_step_30566 : schemeSheafComapDef_13 D U = c.finsetDef_119 {finsetCardDef_60 m {a} b'} := by
      rw [hb']
      exact h_step_46571
    have h_step_30612 : schemeSheafComapDef_13 (D.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
        = (c.sheafFinsetCardDef_2 hU H {a} hH).finsetDef_119 {b'} :=
      AuxNs4495.comap_of_sheaf_finset_lem_2 c hU H {a} hH b' D h_step_30566
    have hiff : (b = s) ↔ (b' = s') := by
      constructor
      · intro h
        apply (finsetCardDef_60 m ({a} : Finset (Fin m))).injective
        rw [hb', hs', h]
      · intro h
        rw [← hb', ← hs', h]
    by_cases hbs : b = s
    · have hL : schemeSheafComapDef_13 ((schemeSheafDef_9 π Z D).comap (schemeSheafDef_9 π Z H).subschemeι)
          ((schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        refine comap_eq_of_scheme_sheaf_lem_105 (schemeSheafDef_9 π Z H) B.domain
          (schemeSheafDef_9 π Z D) ?_
        rw [B.eq_of_sheaf_lem_51 Z D hs aux_sym_5944 b h_step_46571, if_pos hbs]
      have hR : schemeSheafComapDef_13 (schemeSheafDef_9 q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        have h := (B.sheafFinsetCardDef hU hB Z H hs aux_sym_5944 a ha aux_sym_10975 hH s'
            hs' q hq).eq_of_sheaf_lem_51 (Z.comap H.subschemeι)
            (D.comap H.subschemeι) h_step_48698 hZ' b' h_step_30612
        rw [if_pos (hiff.mp hbs)] at h
        exact h
      rw [hL, hR]
    · have hL : schemeSheafComapDef_13 ((schemeSheafDef_9 π Z D).comap (schemeSheafDef_9 π Z H).subschemeι)
          ((schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.aux_sym_7565.sheafFinsetCardDef_2 hB (schemeSheafDef_9 π Z H) {a} hFa).finsetDef_119 {b'} := by
        refine AuxNs4495.comap_of_sheaf_finset_lem_2 B.aux_sym_7565 hB
          (schemeSheafDef_9 π Z H) {a} hFa b' (schemeSheafDef_9 π Z D) ?_
        rw [B.eq_of_sheaf_lem_51 Z D hs aux_sym_5944 b h_step_46571, if_neg hbs, hb']
      have hR : schemeSheafComapDef_13 (schemeSheafDef_9 q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.sheafFinsetCardDef hU hB Z H hs aux_sym_5944 a ha aux_sym_10975 hH s'
              hs' q hq).aux_sym_7565.finsetDef_119 {b'} := by
        have h := (B.sheafFinsetCardDef hU hB Z H hs aux_sym_5944 a ha aux_sym_10975 hH s'
            hs' q hq).eq_of_sheaf_lem_51 (Z.comap H.subschemeι)
            (D.comap H.subschemeι) h_step_48698 hZ' b' h_step_30612
        rw [if_neg (fun hxx => hbs (hiff.mpr hxx))] at h
        exact h
      rw [hL, hR]
      exact eq_of_scheme_finset_lem_4
        (B.aux_sym_7565.sheafFinsetCardDef_2 hB (schemeSheafDef_9 π Z H) {a} hFa)
        (B.sheafFinsetCardDef hU hB Z H hs aux_sym_5944 a ha aux_sym_10975 hH s' hs' q hq).aux_sym_7565
        h_step_42371.symm {b'}

private theorem comap_mem_of_scheme_sheaf_lem_2 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (hπ : AuxNs5124 π Z)
    (q : (schemeSheafDef_9 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (schemeSheafDef_9 π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ} (c : AuxNs4495 p U m)
    {S : Finset (Fin m)} (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) {a : Fin m} (ha : a ∈ S)
    (hH : schemeSheafComapDef_13 H U = c.finsetDef_119 {a})
    (h_step_16601 : schemeSheafComapDef_13 D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ schemeSheafComapDef_13 D U = c.finsetDef_119 {b})
    (x : (schemeSheafDef_9 π Z H).subscheme)
    (hxU : (schemeSheafDef_9 π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) :
    ∃ W : (schemeSheafDef_9 π Z H).subscheme.Opens, x ∈ W ∧
      schemeSheafComapDef_13 ((schemeSheafDef_9 π Z D).comap (schemeSheafDef_9 π Z H).subschemeι) W =
        schemeSheafComapDef_13 (schemeSheafDef_9 q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (schemeSheafDef_9 π Z H).subscheme :=
    of_scheme_sheaf_lem_210 _
  have := of_scheme_sheaf_lem_135 π Z H
  obtain ⟨s, hs, hmem⟩ := mem_of_scheme_sheaf_lem_11 π c S hπ aux_sym_5944
    ((schemeSheafDef_9 π Z H).subschemeι.base x) hxU
  have aux_sym_10975 : a ≠ s := by
    intro h_step_16379
    have h_step_47210 : schemeSheafComapDef_13 H U = c.finsetDef_119 {s} := by rw [hH, h_step_16379]
    have hbot := (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).eq_of_sheaf_lem_13
      Z H hs aux_sym_5944 h_step_47210
    have hx0 : x ∈ (schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ
        (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).domain := hmem
    rw [hbot] at hx0
    exact hx0
  obtain ⟨V, h_step_29619, h_step_24819, hxV⟩ :=
    (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).aux_le_lem_1489
      ((schemeSheafDef_9 π Z H).subschemeι.base x) hmem
  refine ⟨(schemeSheafDef_9 π Z H).subschemeι ⁻¹ᵁ V, hxV, ?_⟩
  exact comap_of_scheme_sheaf_lem_88 ((schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).aux_sym_50 V h_step_29619)
    hU h_step_24819 Z H hs aux_sym_5944 a ha aux_sym_10975 hH D h_step_16601 q hq

theorem comap_of_scheme_sheaf_lem_45 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_step_52795 : AuxNs3933 p Z (H :: E)) (h_step_29535 : H ≤ Z) (hπ : AuxNs5124 π Z)
    (q : (schemeSheafDef_9 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (schemeSheafDef_9 π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (schemeSheafDef_9 π Z D).comap (schemeSheafDef_9 π Z H).subschemeι =
      schemeSheafDef_9 q (Z.comap H.subschemeι) (D.comap H.subschemeι) := by
  refine eq_of_scheme_sheaf_lem_58 _ _ (fun x => ?_)
  by_cases hx : π.base ((schemeSheafDef_9 π Z H).subschemeι.base x) ∈ Z.support
  · obtain ⟨U, hyU, hU, m, c, S, hZc, h_step_49023⟩ :=
      finset_ne_of_scheme_sheaf_lem p Z H E h_step_52795 D hD
        (π.base ((schemeSheafDef_9 π Z H).subschemeι.base x)) hx
    rcases h_step_49023 with h_step_49384 | ⟨a, hH, h_step_16601⟩
    · exact (of_scheme_sheaf_lem_83 π Z H hπ c hZc h_step_49384 x hyU).elim
    · exact comap_mem_of_scheme_sheaf_lem_2 π Z H hπ q hq D hU c hZc
        (mem_of_scheme_sheaf_lem_10 hU c Z H S a h_step_29535 hH hZc
          (π.base ((schemeSheafDef_9 π Z H).subschemeι.base x)) hyU hx) hH h_step_16601 x hyU
  · exact comap_mem_of_scheme_sheaf_lem_7 π Z H q hq D x hx

theorem comap_of_scheme_sheaf_lem_43 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_step_52795 : AuxNs3933 p Z (H :: E)) (h_step_29535 : H ≤ Z) (hπ : AuxNs5124 π Z)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (schemeSheafDef_9 π Z D).comap (schemeSheafDef_9 π Z H).subschemeι =
      schemeSheafDef_9 (schemeSheafDef_25 π Z H) (Z.comap H.subschemeι) (D.comap H.subschemeι) :=
  comap_of_scheme_sheaf_lem_45 p π Z H E h_step_52795 h_step_29535 hπ
    (schemeSheafDef_25 π Z H) (eq_of_scheme_sheaf_lem_196 π Z H) D hD

end AuxNs6572

end
