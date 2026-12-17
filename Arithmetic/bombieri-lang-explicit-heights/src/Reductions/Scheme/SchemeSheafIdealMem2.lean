import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafIdealEq7
import Reductions.Scheme.SchemeSheafIdealEq10
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem mem_of_scheme_sheaf_lem_37 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeSheafComapDef_18 π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (f : Γ(X₁, V.1))
    (hf : t * f ∈ (schemeSheafDef_9 π Z D).ideal V) :
    f ∈ (schemeSheafDef_9 π Z D).ideal V := by
  obtain ⟨n, hn⟩ := (comap_iff_of_scheme_sheaf_lem_10 π Z D V t ht (t * f)).mp hf
  refine (comap_iff_of_scheme_sheaf_lem_10 π Z D V t ht f).mpr ⟨n + 1, ?_⟩
  rw [pow_succ, mul_assoc]
  exact hn

private theorem ideal_eq_of_scheme_sheaf_lem_14 {X : Scheme.{u}} (I : X.IdealSheafData)
    (U V : X.affineOpens) (e : (V : X.Opens) ≤ (U : X.Opens)) (t : Γ(X, (U : X.Opens)))
    (ht : I.ideal U = Ideal.span {t}) :
    ∃ t' : Γ(X, (V : X.Opens)), I.ideal V = Ideal.span {t'} := by
  have e' : (V : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) := e
  have h := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 I (𝟙 X) U V e'
  rw [Scheme.IdealSheafData.comap_id] at h
  refine ⟨(Scheme.Hom.appLE (𝟙 X) (U : X.Opens) (V : X.Opens) e').hom t, ?_⟩
  rw [h, ht, Ideal.map_span, Set.image_singleton]

private theorem mem_of_scheme_lem_25 {W : Scheme.{u}} (P : W.affineOpens)
    (d : Γ(W, (P : W.Opens))) {u : Γ(W, (P : W.Opens))}
    (hu : u ∈ nonZeroDivisors Γ(W, (P : W.Opens))) :
    (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
      ∈ nonZeroDivisors Γ(W, W.basicOpen d) := by
  have := P.2.isLocalization_basicOpen d
  have halg : (algebraMap Γ(W, (P : W.Opens)) Γ(W, W.basicOpen d))
      = (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom := rfl
  have h : algebraMap Γ(W, (P : W.Opens)) Γ(W, W.basicOpen d) u
      ∈ nonZeroDivisors Γ(W, W.basicOpen d) :=
    IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers d)
      (S := Γ(W, W.basicOpen d)) hu
  rwa [halg] at h

private theorem aux_mem_lem_2048 {R : Type u} [CommRing R] {a b : R}
    (hb : b ∈ nonZeroDivisors R) (hab : a ∣ b) : a ∈ nonZeroDivisors R := by
  obtain ⟨c, hc⟩ := hab
  have key : ∀ z : R, a * z = 0 → z = 0 := by
    intro z hz
    refine (mem_nonZeroDivisors_iff.mp hb).1 z ?_
    rw [hc, mul_assoc, mul_comm c z, ← mul_assoc, hz, zero_mul]
  exact mem_nonZeroDivisors_iff.mpr ⟨key, fun z hz => key z (by rw [mul_comm]; exact hz)⟩

private theorem eq_zero_of_scheme_lem_8 {W : Scheme.{u}} (U : W.Opens) (x : Γ(W, U))
    (h : ∀ w ∈ U, ∃ (P : W.Opens) (hP : P ≤ U), w ∈ P ∧
      (W.presheaf.map (homOfLE hP).op).hom x = 0) : x = 0 := by
  classical
  choose P hP hmem aux_sym_6647 using h
  refine TopCat.Sheaf.eq_of_locally_eq' W.sheaf
    (fun w : { w : ↥W // w ∈ U } => P w.1 w.2) U
    (fun w => homOfLE (hP w.1 w.2)) ?_ x 0 ?_
  · exact fun w hw => Opens.mem_iSup.mpr ⟨⟨w, hw⟩, hmem w hw⟩
  · intro w
    rw [map_zero]
    exact aux_sym_6647 w.1 w.2

theorem le_of_scheme_sheaf_lem_104 {X X₁ S : Scheme.{u}}
    (j : S ⟶ X) (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    j.ker ≤ ((schemeSheafDef_9 π Z j.ker).subschemeι ≫ π).ker := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.le_map_iff_comap_le]
  exact comap_le_of_scheme_sheaf_lem_15 π Z j.ker

theorem eq_of_scheme_sheaf_lem_18 {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ∃ q : (schemeSheafDef_9 π Z j.ker).subscheme ⟶ S,
      q ≫ j = (schemeSheafDef_9 π Z j.ker).subschemeι ≫ π :=
  ⟨AlgebraicGeometry.IsClosedImmersion.lift j ((schemeSheafDef_9 π Z j.ker).subschemeι ≫ π)
      (le_of_scheme_sheaf_lem_104 j π Z),
    AlgebraicGeometry.IsClosedImmersion.lift_fac j _ _⟩

def schemeSheafDef {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    (schemeSheafDef_9 π Z j.ker).subscheme ⟶ S :=
  (eq_of_scheme_sheaf_lem_18 j π Z).choose

theorem eq_of_scheme_sheaf_lem_203 {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    schemeSheafDef j π Z ≫ j = (schemeSheafDef_9 π Z j.ker).subschemeι ≫ π :=
  (eq_of_scheme_sheaf_lem_18 j π Z).choose_spec

theorem comap_of_scheme_sheaf_lem_114 {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (h : AuxNs5124 π Z) :
    AuxNs5124 (schemeSheafDef j π Z) (Z.comap j) := by
  have : QuasiCompact (schemeSheafComapDef_18 π Z j.ker) :=
    AuxNs6572.of_scheme_sheaf_lem_135 π Z j.ker
  have hcomap : (Z.comap j).comap (schemeSheafDef j π Z)
      = (Z.comap π).comap (schemeSheafDef_9 π Z j.ker).subschemeι := by
    rw [← Scheme.IdealSheafData.comap_comp, eq_of_scheme_sheaf_lem_203,
      Scheme.IdealSheafData.comap_comp]
  refine ⟨?_, ?_⟩
  · rw [hcomap]
    intro x
    obtain ⟨V, t, hxV, -, h_step_52801⟩ := h.1 ((schemeSheafDef_9 π Z j.ker).subschemeι.base x)
    refine ⟨⟨(schemeSheafDef_9 π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens),
      V.2.preimage (schemeSheafDef_9 π Z j.ker).subschemeι⟩,
      ((schemeSheafDef_9 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t, hxV, ?_, ?_⟩
    · have key : ∀ z : Γ((schemeSheafDef_9 π Z j.ker).subscheme,
          (schemeSheafDef_9 π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens)),
          z * ((schemeSheafDef_9 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t = 0 → z = 0 := by
        intro z hz
        have hinj : Function.Injective
            ⇑(((schemeSheafDef_9 π Z j.ker).subschemeObjIso V).hom.hom) := by
          intro A B hAB
          have h1 : ((((schemeSheafDef_9 π Z j.ker).subschemeObjIso V).hom ≫
              ((schemeSheafDef_9 π Z j.ker).subschemeObjIso V).inv).hom) A
              = ((((schemeSheafDef_9 π Z j.ker).subschemeObjIso V).hom ≫
              ((schemeSheafDef_9 π Z j.ker).subschemeObjIso V).inv).hom) B := by
            simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hAB]
          simpa using h1
        have h_step_39537 : ((schemeSheafDef_9 π Z j.ker).subschemeι.app (V : X₁.Opens))
            ≫ ((schemeSheafDef_9 π Z j.ker).subschemeObjIso V).hom
            = CommRingCat.ofHom (Ideal.Quotient.mk ((schemeSheafDef_9 π Z j.ker).ideal V)) := by
          rw [Scheme.IdealSheafData.subschemeι_app, Category.assoc, Iso.inv_hom_id,
            Category.comp_id]
        have hft : (((schemeSheafDef_9 π Z j.ker).subschemeObjIso V).hom.hom)
            (((schemeSheafDef_9 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t)
            = Ideal.Quotient.mk ((schemeSheafDef_9 π Z j.ker).ideal V) t := by
          have h2 : ((((schemeSheafDef_9 π Z j.ker).subschemeι.app (V : X₁.Opens))
              ≫ ((schemeSheafDef_9 π Z j.ker).subschemeObjIso V).hom).hom) t
              = (((schemeSheafDef_9 π Z j.ker).subschemeObjIso V).hom.hom)
                (((schemeSheafDef_9 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t) := by
            rw [CommRingCat.hom_comp]; rfl
          rw [← h2, h_step_39537]
          rfl
        obtain ⟨z₀, hz₀⟩ := Ideal.Quotient.mk_surjective
          ((((schemeSheafDef_9 π Z j.ker).subschemeObjIso V).hom.hom) z)
        have h1 : (((schemeSheafDef_9 π Z j.ker).subschemeObjIso V).hom.hom) z *
            (((schemeSheafDef_9 π Z j.ker).subschemeObjIso V).hom.hom)
              (((schemeSheafDef_9 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t) = 0 := by
          rw [← map_mul, hz, map_zero]
        rw [hft, ← hz₀] at h1
        have h2 : Ideal.Quotient.mk ((schemeSheafDef_9 π Z j.ker).ideal V) (z₀ * t) = 0 := by
          rw [map_mul]; exact h1
        have h3 : z₀ * t ∈ (schemeSheafDef_9 π Z j.ker).ideal V :=
          (Ideal.Quotient.eq_zero_iff_mem).mp h2
        have h4 : z₀ ∈ (schemeSheafDef_9 π Z j.ker).ideal V :=
          mem_of_scheme_sheaf_lem_37 π Z j.ker V t h_step_52801 z₀ (by rwa [mul_comm] at h3)
        have h5 : (((schemeSheafDef_9 π Z j.ker).subschemeObjIso V).hom.hom) z = 0 := by
          rw [← hz₀]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr h4
        refine hinj ?_
        rw [h5, map_zero]
      rw [mem_nonZeroDivisors_iff]
      exact ⟨fun z hz => key z (by rw [mul_comm]; exact hz), key⟩
    · rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (Z.comap π)
          (schemeSheafDef_9 π Z j.ker).subschemeι V
          ⟨(schemeSheafDef_9 π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens),
            V.2.preimage (schemeSheafDef_9 π Z j.ker).subschemeι⟩ le_rfl,
        h_step_52801, Ideal.map_span, Scheme.Hom.appLE_eq_app, Set.image_singleton]
  · intro W g hg
    have h_step_26884 : AuxNs5008 (Z.comap (g ≫ j)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hg
    obtain ⟨a, h_step_40727⟩ : ∃ a : W ⟶ X₁, a ≫ π = g ≫ j :=
      ⟨h.lift (g ≫ j) h_step_26884, h.aux_eq_lem_187 (g ≫ j) h_step_26884⟩
    have h_step_37388 : (Z.comap j).comap g = (Z.comap π).comap a := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_step_40727]
    have h_step_55621 : (j.ker).comap π ≤ Scheme.Hom.ker a := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp, h_step_40727]
      apply Scheme.Hom.le_ker_comp
    have h_step_43657 : schemeSheafDef_9 π Z j.ker ≤ Scheme.Hom.ker a := by
      have aux_sym_5181 : Scheme.Hom.ker a = Scheme.IdealSheafData.ofIdeals
          (fun U : X₁.affineOpens => RingHom.ker ((a.app (U : X₁.Opens)).hom)) := rfl
      rw [aux_sym_5181, Scheme.IdealSheafData.le_ofIdeals_iff]
      intro V s hs
      rw [RingHom.mem_ker]
      refine eq_zero_of_scheme_lem_8 (a ⁻¹ᵁ (V : X₁.Opens)) ((a.app (V : X₁.Opens)).hom s) ?_
      intro w hw
      obtain ⟨V₀, t₀, h_step_32542, -, h_step_52016⟩ := h.1 (a.base w)
      obtain ⟨c, hcle, h_step_22292⟩ :=
        V.2.exists_basicOpen_le (⟨a.base w, h_step_32542⟩ : ↥(V₀ : X₁.Opens)) hw
      obtain ⟨P₀, u, h_step_43408, h_step_53785, h_step_8457⟩ := hg w
      have hwc : w ∈ a ⁻¹ᵁ (X₁.basicOpen c) := h_step_22292
      obtain ⟨d, h_step_27260, hdmem⟩ :=
        P₀.2.exists_basicOpen_le (⟨w, hwc⟩ : ↥(a ⁻¹ᵁ (X₁.basicOpen c))) h_step_43408
      have h_step_1610 : ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
          ≤ ((V₀ : X₁.affineOpens) : X₁.Opens) := hcle
      have h_step_25534 : ((W.affineBasicOpen d : W.affineOpens) : W.Opens)
          ≤ a ⁻¹ᵁ ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens) := h_step_27260
      have h_step_33677 : ((W.affineBasicOpen d : W.affineOpens) : W.Opens) ≤ a ⁻¹ᵁ (V : X₁.Opens) :=
        fun z hz => X₁.basicOpen_le c (h_step_27260 hz)
      have h_step_35719 : ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens) ≤ (V : X₁.Opens) :=
        X₁.basicOpen_le c
      obtain ⟨t', ht'⟩ :=
        ideal_eq_of_scheme_sheaf_lem_14 (Z.comap π) V₀ (X₁.affineBasicOpen c) h_step_1610 t₀ h_step_52016
      have hs₁ : (X₁.presheaf.map (homOfLE h_step_35719).op).hom s
          ∈ (schemeSheafDef_9 π Z j.ker).ideal (X₁.affineBasicOpen c) := by
        rw [← Scheme.IdealSheafData.map_ideal_basicOpen]
        exact Ideal.mem_map_of_mem _ hs
      obtain ⟨n, hn⟩ := (comap_iff_of_scheme_sheaf_lem_10 π Z j.ker (X₁.affineBasicOpen c) t' ht'
        ((X₁.presheaf.map (homOfLE h_step_35719).op).hom s)).mp hs₁
      have h_step_25488 : (a.app ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)).hom
          (t' ^ n * (X₁.presheaf.map (homOfLE h_step_35719).op).hom s) = 0 := by
        have h1 := (Scheme.IdealSheafData.le_def.mp h_step_55621) (X₁.affineBasicOpen c) hn
        exact RingHom.mem_ker.mp (Scheme.Hom.ideal_ker_le a _ h1)
      have hφ : Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_25534
          = a.app ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ≫ W.presheaf.map (homOfLE h_step_25534).op := rfl
      have h_step_51880 : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_25534).hom
          (t' ^ n * (X₁.presheaf.map (homOfLE h_step_35719).op).hom s) = 0 := by
        rw [hφ, CommRingCat.hom_comp, RingHom.comp_apply, h_step_25488, map_zero]
      have h_step_27864 : ((Scheme.Hom.appLE a
              ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_25534).hom t') ^ n *
          (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_25534).hom
            ((X₁.presheaf.map (homOfLE h_step_35719).op).hom s) = 0 := by
        rw [← map_pow, ← map_mul]
        exact h_step_51880
      have h_step_21942 : ((Z.comap π).comap a).ideal (W.affineBasicOpen d)
          = Ideal.span {(W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u} := by
        rw [← Scheme.IdealSheafData.map_ideal_basicOpen, ← h_step_37388, h_step_8457, Ideal.map_span,
          Set.image_singleton]
      have h_step_46019 : ((Z.comap π).comap a).ideal (W.affineBasicOpen d)
          = Ideal.span {(Scheme.Hom.appLE a
              ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_25534).hom t'} := by
        rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (Z.comap π) a
            (X₁.affineBasicOpen c) (W.affineBasicOpen d) h_step_25534, ht', Ideal.map_span,
          Set.image_singleton]
      have h_step_34554 : (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
          ∈ nonZeroDivisors _ := mem_of_scheme_lem_25 P₀ d h_step_53785
      have hdvd : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_25534).hom t' ∣
          (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u := by
        have hmem : (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
            ∈ Ideal.span {(Scheme.Hom.appLE a
                ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
                ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_25534).hom t'} := by
          rw [← h_step_46019, h_step_21942]
          exact Ideal.mem_span_singleton_self _
        exact Ideal.mem_span_singleton.mp hmem
      have h_step_45778 := aux_mem_lem_2048 h_step_34554 hdvd
      have h_step_36250 := Submonoid.pow_mem (nonZeroDivisors _) h_step_45778 n
      have h_step_26588 : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_25534).hom
          ((X₁.presheaf.map (homOfLE h_step_35719).op).hom s) = 0 :=
        (mem_nonZeroDivisors_iff.mp h_step_36250).1 _ h_step_27864
      refine ⟨((W.affineBasicOpen d : W.affineOpens) : W.Opens), h_step_33677, hdmem, ?_⟩
      have hsplit := Scheme.Hom.map_appLE a h_step_25534 (homOfLE h_step_35719).op
      have h0 : ((X₁.presheaf.map (homOfLE h_step_35719).op
            ≫ Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
                ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_25534).hom) s = 0 := by
        rw [CommRingCat.hom_comp, RingHom.comp_apply]
        exact h_step_26588
      rw [hsplit] at h0
      have h_step_12015 : (W.presheaf.map (homOfLE h_step_33677).op).hom ((a.app (V : X₁.Opens)).hom s)
          = (Scheme.Hom.appLE a (V : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_33677).hom s := rfl
      rw [h_step_12015]
      exact h0
    have h_step_39702 : Scheme.Hom.ker (schemeSheafDef_9 π Z j.ker).subschemeι
        ≤ Scheme.Hom.ker a := by
      rwa [Scheme.IdealSheafData.ker_subschemeι]
    have h_step_5969 : AlgebraicGeometry.IsClosedImmersion.lift
        (schemeSheafDef_9 π Z j.ker).subschemeι a h_step_39702
        ≫ (schemeSheafDef_9 π Z j.ker).subschemeι = a :=
      AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
    refine ⟨AlgebraicGeometry.IsClosedImmersion.lift
      (schemeSheafDef_9 π Z j.ker).subschemeι a h_step_39702, ?_, ?_⟩
    · have hfac : (AlgebraicGeometry.IsClosedImmersion.lift
          (schemeSheafDef_9 π Z j.ker).subschemeι a h_step_39702
          ≫ schemeSheafDef j π Z) ≫ j = g ≫ j := by
        rw [Category.assoc, eq_of_scheme_sheaf_lem_203, ← Category.assoc, h_step_5969, h_step_40727]
      exact (cancel_mono j).mp hfac
    · intro y hy
      have h1 : (y ≫ (schemeSheafDef_9 π Z j.ker).subschemeι) ≫ π = g ≫ j := by
        rw [Category.assoc, ← eq_of_scheme_sheaf_lem_203, ← Category.assoc, hy]
      have h2 : ((AlgebraicGeometry.IsClosedImmersion.lift
          (schemeSheafDef_9 π Z j.ker).subschemeι a h_step_39702)
          ≫ (schemeSheafDef_9 π Z j.ker).subschemeι) ≫ π = g ≫ j := by
        rw [h_step_5969, h_step_40727]
      have h3 := h.aux_eq_lem_244 h_step_26884 h1 h2
      exact (cancel_mono (schemeSheafDef_9 π Z j.ker).subschemeι).mp h3

theorem of_scheme_sheaf_lem_124 {X X₁ : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (h : AuxNs5124 π Z) : AlgebraicGeometry.IsLocallyNoetherian X₁ := by
  have : AlgebraicGeometry.IsProper π := aux_lem_32509 X X₁ π Z h
  exact AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian π

theorem aux_lem_32118 : AuxNs5746.{u} := by
  intro X X₁ S hX j hj π Z hπ _
  have := hX
  have := hj
  have := of_scheme_sheaf_lem_124 π Z hπ
  exact ⟨schemeSheafDef j π Z, eq_of_scheme_sheaf_lem_203 j π Z,
    comap_of_scheme_sheaf_lem_114 j π Z hπ⟩

theorem comap_of_scheme_sheaf_lem_32 {X X₁ S T : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (hπ : AuxNs5124 π Z)
    (ι : T ⟶ X₁) [AlgebraicGeometry.IsClosedImmersion ι]
    (hι : ι.ker = schemeSheafDef_9 π Z j.ker) (ψ : T ⟶ S)
    (hψ : ψ ≫ j = ι ≫ π) :
    AuxNs5124 ψ (Z.comap j) := by
  have h_step_39702 : Scheme.Hom.ker (schemeSheafDef_9 π Z j.ker).subschemeι = Scheme.Hom.ker ι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hι]
  have hu : AlgebraicGeometry.IsClosedImmersion.lift
      (schemeSheafDef_9 π Z j.ker).subschemeι ι (le_of_eq h_step_39702)
      ≫ (schemeSheafDef_9 π Z j.ker).subschemeι = ι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have aux_sym_6589 : AlgebraicGeometry.IsClosedImmersion.lift ι
      (schemeSheafDef_9 π Z j.ker).subschemeι (le_of_eq h_step_39702.symm) ≫ ι
      = (schemeSheafDef_9 π Z j.ker).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift
      (schemeSheafDef_9 π Z j.ker).subschemeι ι (le_of_eq h_step_39702)) := by
    refine ⟨AlgebraicGeometry.IsClosedImmersion.lift ι
      (schemeSheafDef_9 π Z j.ker).subschemeι (le_of_eq h_step_39702.symm), ?_, ?_⟩
    · refine (cancel_mono ι).mp ?_
      rw [Category.assoc, aux_sym_6589, hu, Category.id_comp]
    · refine (cancel_mono (schemeSheafDef_9 π Z j.ker).subschemeι).mp ?_
      rw [Category.assoc, hu, aux_sym_6589, Category.id_comp]
  refine of_scheme_sheaf_lem_48 ψ (schemeSheafDef j π Z)
    (AlgebraicGeometry.IsClosedImmersion.lift
      (schemeSheafDef_9 π Z j.ker).subschemeι ι (le_of_eq h_step_39702)) ?_ (Z.comap j)
    (comap_of_scheme_sheaf_lem_114 j π Z hπ)
  refine (cancel_mono j).mp ?_
  rw [Category.assoc, eq_of_scheme_sheaf_lem_203, ← Category.assoc, hu, hψ]

theorem of_scheme_sheaf_lem_266 {W : Scheme.{u}} (J : W.IdealSheafData) (aux_sym_5952 : J = ⊤) :
    AuxNs5124 (𝟙 W) J := by
  subst aux_sym_5952
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_id]
    exact sheaf_of_scheme_lem_3 W
  · intro V g hg
    refine ⟨g, Category.comp_id g, ?_⟩
    intro y hy
    rw [Category.comp_id] at hy
    exact hy

end AuxNs6572

end
