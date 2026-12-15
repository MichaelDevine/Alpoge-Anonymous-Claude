import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq42
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_mem_of_ideal_scheme_lem_62 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (f : Γ(X₁, V.1))
    (hf : t * f ∈ (idealIdealSchemeDef_4 π Z D).ideal V) :
    f ∈ (idealIdealSchemeDef_4 π Z D).ideal V := by
  obtain ⟨n, hn⟩ := (schemes_curves_mem_of_ideal_scheme_lem_58 π Z D V t ht (t * f)).mp hf
  refine (schemes_curves_mem_of_ideal_scheme_lem_58 π Z D V t ht f).mpr ⟨n + 1, ?_⟩
  rw [pow_succ, mul_assoc]
  exact hn

private theorem ideal_eq_of_scheme_lem_116 {X : Scheme.{u}} (I : X.IdealSheafData)
    (U V : X.affineOpens) (e : (V : X.Opens) ≤ (U : X.Opens)) (t : Γ(X, (U : X.Opens)))
    (ht : I.ideal U = Ideal.span {t}) :
    ∃ t' : Γ(X, (V : X.Opens)), I.ideal V = Ideal.span {t'} := by
  have e' : (V : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) := e
  have h := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I (𝟙 X) U V e'
  rw [Scheme.IdealSheafData.comap_id] at h
  refine ⟨(Scheme.Hom.appLE (𝟙 X) (U : X.Opens) (V : X.Opens) e').hom t, ?_⟩
  rw [h, ht, Ideal.map_span, Set.image_singleton]

private theorem schemes_curves_mem_of_scheme_lem_22 {W : Scheme.{u}} (P : W.affineOpens)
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

private theorem schemes_curves_mem_lem_326 {R : Type u} [CommRing R] {a b : R}
    (hb : b ∈ nonZeroDivisors R) (hab : a ∣ b) : a ∈ nonZeroDivisors R := by
  obtain ⟨c, hc⟩ := hab
  have key : ∀ z : R, a * z = 0 → z = 0 := by
    intro z hz
    refine (mem_nonZeroDivisors_iff.mp hb).1 z ?_
    rw [hc, mul_assoc, mul_comm c z, ← mul_assoc, hz, zero_mul]
  exact mem_nonZeroDivisors_iff.mpr ⟨key, fun z hz => key z (by rw [mul_comm]; exact hz)⟩

private theorem schemes_curves_eq_zero_of_scheme_lem_6 {W : Scheme.{u}} (U : W.Opens) (x : Γ(W, U))
    (h : ∀ w ∈ U, ∃ (P : W.Opens) (hP : P ≤ U), w ∈ P ∧
      (W.presheaf.map (homOfLE hP).op).hom x = 0) : x = 0 := by
  classical
  choose P hP hmem witt_subspace_eq_zero_lem_174 using h
  refine TopCat.Sheaf.eq_of_locally_eq' W.sheaf
    (fun w : { w : ↥W // w ∈ U } => P w.1 w.2) U
    (fun w => homOfLE (hP w.1 w.2)) ?_ x 0 ?_
  · exact fun w hw => Opens.mem_iSup.mpr ⟨⟨w, hw⟩, hmem w hw⟩
  · intro w
    rw [map_zero]
    exact witt_subspace_eq_zero_lem_174 w.1 w.2

theorem schemes_curves_le_of_ideal_scheme_lem_196 {X X₁ S : Scheme.{u}}
    (j : S ⟶ X) (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    j.ker ≤ ((idealIdealSchemeDef_4 π Z j.ker).subschemeι ≫ π).ker := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.le_map_iff_comap_le]
  exact schemes_curves_le_of_ideal_scheme_lem_156 π Z j.ker

theorem schemes_curves_eq_of_ideal_closed_lem_4 {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ∃ q : (idealIdealSchemeDef_4 π Z j.ker).subscheme ⟶ S,
      q ≫ j = (idealIdealSchemeDef_4 π Z j.ker).subschemeι ≫ π :=
  ⟨AlgebraicGeometry.IsClosedImmersion.lift j ((idealIdealSchemeDef_4 π Z j.ker).subschemeι ≫ π)
      (schemes_curves_le_of_ideal_scheme_lem_196 j π Z),
    AlgebraicGeometry.IsClosedImmersion.lift_fac j _ _⟩

def idealClosedDef {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    (idealIdealSchemeDef_4 π Z j.ker).subscheme ⟶ S :=
  (schemes_curves_eq_of_ideal_closed_lem_4 j π Z).choose

theorem schemes_curves_eq_of_ideal_closed_lem_16 {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    idealClosedDef j π Z ≫ j = (idealIdealSchemeDef_4 π Z j.ker).subschemeι ≫ π :=
  (schemes_curves_eq_of_ideal_closed_lem_4 j π Z).choose_spec

theorem schemes_curves_prop_of_ideal_closed_lem_46 {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (h : SchemesCurvesNs742 π Z) :
    SchemesCurvesNs742 (idealClosedDef j π Z) (Z.comap j) := by
  have : QuasiCompact (schemeIdealSchemeDef_16 π Z j.ker) :=
    SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_256 π Z j.ker
  have hcomap : (Z.comap j).comap (idealClosedDef j π Z)
      = (Z.comap π).comap (idealIdealSchemeDef_4 π Z j.ker).subschemeι := by
    rw [← Scheme.IdealSheafData.comap_comp, schemes_curves_eq_of_ideal_closed_lem_16,
      Scheme.IdealSheafData.comap_comp]
  refine ⟨?_, ?_⟩
  · rw [hcomap]
    intro x
    obtain ⟨V, t, hxV, -, h_step_hyp_59656⟩ := h.1 ((idealIdealSchemeDef_4 π Z j.ker).subschemeι.base x)
    refine ⟨⟨(idealIdealSchemeDef_4 π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens),
      V.2.preimage (idealIdealSchemeDef_4 π Z j.ker).subschemeι⟩,
      ((idealIdealSchemeDef_4 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t, hxV, ?_, ?_⟩
    · have key : ∀ z : Γ((idealIdealSchemeDef_4 π Z j.ker).subscheme,
          (idealIdealSchemeDef_4 π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens)),
          z * ((idealIdealSchemeDef_4 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t = 0 → z = 0 := by
        intro z hz
        have hinj : Function.Injective
            ⇑(((idealIdealSchemeDef_4 π Z j.ker).subschemeObjIso V).hom.hom) := by
          intro A B hAB
          have h1 : ((((idealIdealSchemeDef_4 π Z j.ker).subschemeObjIso V).hom ≫
              ((idealIdealSchemeDef_4 π Z j.ker).subschemeObjIso V).inv).hom) A
              = ((((idealIdealSchemeDef_4 π Z j.ker).subschemeObjIso V).hom ≫
              ((idealIdealSchemeDef_4 π Z j.ker).subschemeObjIso V).inv).hom) B := by
            simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hAB]
          simpa using h1
        have h_step_hyp_44788 : ((idealIdealSchemeDef_4 π Z j.ker).subschemeι.app (V : X₁.Opens))
            ≫ ((idealIdealSchemeDef_4 π Z j.ker).subschemeObjIso V).hom
            = CommRingCat.ofHom (Ideal.Quotient.mk ((idealIdealSchemeDef_4 π Z j.ker).ideal V)) := by
          rw [Scheme.IdealSheafData.subschemeι_app, Category.assoc, Iso.inv_hom_id,
            Category.comp_id]
        have hft : (((idealIdealSchemeDef_4 π Z j.ker).subschemeObjIso V).hom.hom)
            (((idealIdealSchemeDef_4 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t)
            = Ideal.Quotient.mk ((idealIdealSchemeDef_4 π Z j.ker).ideal V) t := by
          have h2 : ((((idealIdealSchemeDef_4 π Z j.ker).subschemeι.app (V : X₁.Opens))
              ≫ ((idealIdealSchemeDef_4 π Z j.ker).subschemeObjIso V).hom).hom) t
              = (((idealIdealSchemeDef_4 π Z j.ker).subschemeObjIso V).hom.hom)
                (((idealIdealSchemeDef_4 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t) := by
            rw [CommRingCat.hom_comp]; rfl
          rw [← h2, h_step_hyp_44788]
          rfl
        obtain ⟨z₀, hz₀⟩ := Ideal.Quotient.mk_surjective
          ((((idealIdealSchemeDef_4 π Z j.ker).subschemeObjIso V).hom.hom) z)
        have h1 : (((idealIdealSchemeDef_4 π Z j.ker).subschemeObjIso V).hom.hom) z *
            (((idealIdealSchemeDef_4 π Z j.ker).subschemeObjIso V).hom.hom)
              (((idealIdealSchemeDef_4 π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t) = 0 := by
          rw [← map_mul, hz, map_zero]
        rw [hft, ← hz₀] at h1
        have h2 : Ideal.Quotient.mk ((idealIdealSchemeDef_4 π Z j.ker).ideal V) (z₀ * t) = 0 := by
          rw [map_mul]; exact h1
        have h3 : z₀ * t ∈ (idealIdealSchemeDef_4 π Z j.ker).ideal V :=
          (Ideal.Quotient.eq_zero_iff_mem).mp h2
        have h4 : z₀ ∈ (idealIdealSchemeDef_4 π Z j.ker).ideal V :=
          schemes_curves_mem_of_ideal_scheme_lem_62 π Z j.ker V t h_step_hyp_59656 z₀ (by rwa [mul_comm] at h3)
        have h5 : (((idealIdealSchemeDef_4 π Z j.ker).subschemeObjIso V).hom.hom) z = 0 := by
          rw [← hz₀]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr h4
        refine hinj ?_
        rw [h5, map_zero]
      rw [mem_nonZeroDivisors_iff]
      exact ⟨fun z hz => key z (by rw [mul_comm]; exact hz), key⟩
    · rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (Z.comap π)
          (idealIdealSchemeDef_4 π Z j.ker).subschemeι V
          ⟨(idealIdealSchemeDef_4 π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens),
            V.2.preimage (idealIdealSchemeDef_4 π Z j.ker).subschemeι⟩ le_rfl,
        h_step_hyp_59656, Ideal.map_span, Scheme.Hom.appLE_eq_app, Set.image_singleton]
  · intro W g hg
    have h_step_hyp_30466 : SchemesCurvesNs714 (Z.comap (g ≫ j)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hg
    obtain ⟨a, h_step_hyp_46132⟩ : ∃ a : W ⟶ X₁, a ≫ π = g ≫ j :=
      ⟨h.lift (g ≫ j) h_step_hyp_30466, h.closed_eq_of_scheme_lem (g ≫ j) h_step_hyp_30466⟩
    have h_eq_hyp_6498 : (Z.comap j).comap g = (Z.comap π).comap a := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_step_hyp_46132]
    have h_step_hyp_62832 : (j.ker).comap π ≤ Scheme.Hom.ker a := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp, h_step_hyp_46132]
      apply Scheme.Hom.le_ker_comp
    have h_scheme_le_hyp_2 : idealIdealSchemeDef_4 π Z j.ker ≤ Scheme.Hom.ker a := by
      have det_exists_lem_30 : Scheme.Hom.ker a = Scheme.IdealSheafData.ofIdeals
          (fun U : X₁.affineOpens => RingHom.ker ((a.app (U : X₁.Opens)).hom)) := rfl
      rw [det_exists_lem_30, Scheme.IdealSheafData.le_ofIdeals_iff]
      intro V s hs
      rw [RingHom.mem_ker]
      refine schemes_curves_eq_zero_of_scheme_lem_6 (a ⁻¹ᵁ (V : X₁.Opens)) ((a.app (V : X₁.Opens)).hom s) ?_
      intro w hw
      obtain ⟨V₀, t₀, h_step_hyp_36866, -, h_step_hyp_58768⟩ := h.1 (a.base w)
      obtain ⟨c, hcle, h_mem_hyp_1790⟩ :=
        V.2.exists_basicOpen_le (⟨a.base w, h_step_hyp_36866⟩ : ↥(V₀ : X₁.Opens)) hw
      obtain ⟨P₀, u, h_step_hyp_49062, h_step_hyp_60780, h_step_hyp_9618⟩ := hg w
      have hwc : w ∈ a ⁻¹ᵁ (X₁.basicOpen c) := h_mem_hyp_1790
      obtain ⟨d, h_le_hyp_7622, hdmem⟩ :=
        P₀.2.exists_basicOpen_le (⟨w, hwc⟩ : ↥(a ⁻¹ᵁ (X₁.basicOpen c))) h_step_hyp_49062
      have h_step_hyp_1854 : ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
          ≤ ((V₀ : X₁.affineOpens) : X₁.Opens) := hcle
      have h_step_hyp_28890 : ((W.affineBasicOpen d : W.affineOpens) : W.Opens)
          ≤ a ⁻¹ᵁ ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens) := h_le_hyp_7622
      have h_step_hyp_38140 : ((W.affineBasicOpen d : W.affineOpens) : W.Opens) ≤ a ⁻¹ᵁ (V : X₁.Opens) :=
        fun z hz => X₁.basicOpen_le c (h_le_hyp_7622 hz)
      have h_step_hyp_40454 : ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens) ≤ (V : X₁.Opens) :=
        X₁.basicOpen_le c
      obtain ⟨t', ht'⟩ :=
        ideal_eq_of_scheme_lem_116 (Z.comap π) V₀ (X₁.affineBasicOpen c) h_step_hyp_1854 t₀ h_step_hyp_58768
      have hs₁ : (X₁.presheaf.map (homOfLE h_step_hyp_40454).op).hom s
          ∈ (idealIdealSchemeDef_4 π Z j.ker).ideal (X₁.affineBasicOpen c) := by
        rw [← Scheme.IdealSheafData.map_ideal_basicOpen]
        exact Ideal.mem_map_of_mem _ hs
      obtain ⟨n, hn⟩ := (schemes_curves_mem_of_ideal_scheme_lem_58 π Z j.ker (X₁.affineBasicOpen c) t' ht'
        ((X₁.presheaf.map (homOfLE h_step_hyp_40454).op).hom s)).mp hs₁
      have h_step_hyp_28848 : (a.app ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)).hom
          (t' ^ n * (X₁.presheaf.map (homOfLE h_step_hyp_40454).op).hom s) = 0 := by
        have h1 := (Scheme.IdealSheafData.le_def.mp h_step_hyp_62832) (X₁.affineBasicOpen c) hn
        exact RingHom.mem_ker.mp (Scheme.Hom.ideal_ker_le a _ h1)
      have hφ : Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_hyp_28890
          = a.app ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ≫ W.presheaf.map (homOfLE h_step_hyp_28890).op := rfl
      have h_scheme_hyp_56 : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_hyp_28890).hom
          (t' ^ n * (X₁.presheaf.map (homOfLE h_step_hyp_40454).op).hom s) = 0 := by
        rw [hφ, CommRingCat.hom_comp, RingHom.comp_apply, h_step_hyp_28848, map_zero]
      have h_scheme_hyp_28 : ((Scheme.Hom.appLE a
              ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_hyp_28890).hom t') ^ n *
          (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_hyp_28890).hom
            ((X₁.presheaf.map (homOfLE h_step_hyp_40454).op).hom s) = 0 := by
        rw [← map_pow, ← map_mul]
        exact h_scheme_hyp_56
      have h_step_hyp_24792 : ((Z.comap π).comap a).ideal (W.affineBasicOpen d)
          = Ideal.span {(W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u} := by
        rw [← Scheme.IdealSheafData.map_ideal_basicOpen, ← h_eq_hyp_6498, h_step_hyp_9618, Ideal.map_span,
          Set.image_singleton]
      have h_step_hyp_51964 : ((Z.comap π).comap a).ideal (W.affineBasicOpen d)
          = Ideal.span {(Scheme.Hom.appLE a
              ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_hyp_28890).hom t'} := by
        rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (Z.comap π) a
            (X₁.affineBasicOpen c) (W.affineBasicOpen d) h_step_hyp_28890, ht', Ideal.map_span,
          Set.image_singleton]
      have h_step_hyp_39104 : (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
          ∈ nonZeroDivisors _ := schemes_curves_mem_of_scheme_lem_22 P₀ d h_step_hyp_60780
      have hdvd : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_hyp_28890).hom t' ∣
          (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u := by
        have hmem : (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
            ∈ Ideal.span {(Scheme.Hom.appLE a
                ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
                ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_hyp_28890).hom t'} := by
          rw [← h_step_hyp_51964, h_step_hyp_24792]
          exact Ideal.mem_span_singleton_self _
        exact Ideal.mem_span_singleton.mp hmem
      have h_eq_hyp_7964 := schemes_curves_mem_lem_326 h_step_hyp_39104 hdvd
      have h_eq_hyp_6308 := Submonoid.pow_mem (nonZeroDivisors _) h_eq_hyp_7964 n
      have h_card_le_hyp_212 : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_hyp_28890).hom
          ((X₁.presheaf.map (homOfLE h_step_hyp_40454).op).hom s) = 0 :=
        (mem_nonZeroDivisors_iff.mp h_eq_hyp_6308).1 _ h_scheme_hyp_28
      refine ⟨((W.affineBasicOpen d : W.affineOpens) : W.Opens), h_step_hyp_38140, hdmem, ?_⟩
      have hsplit := Scheme.Hom.map_appLE a h_step_hyp_28890 (homOfLE h_step_hyp_40454).op
      have h0 : ((X₁.presheaf.map (homOfLE h_step_hyp_40454).op
            ≫ Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
                ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_hyp_28890).hom) s = 0 := by
        rw [CommRingCat.hom_comp, RingHom.comp_apply]
        exact h_card_le_hyp_212
      rw [hsplit] at h0
      have h_zmod_eq_hyp_14 : (W.presheaf.map (homOfLE h_step_hyp_38140).op).hom ((a.app (V : X₁.Opens)).hom s)
          = (Scheme.Hom.appLE a (V : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_step_hyp_38140).hom s := rfl
      rw [h_zmod_eq_hyp_14]
      exact h0
    have h_scheme_hyp_38 : Scheme.Hom.ker (idealIdealSchemeDef_4 π Z j.ker).subschemeι
        ≤ Scheme.Hom.ker a := by
      rwa [Scheme.IdealSheafData.ker_subschemeι]
    have h_closed_hyp_22 : AlgebraicGeometry.IsClosedImmersion.lift
        (idealIdealSchemeDef_4 π Z j.ker).subschemeι a h_scheme_hyp_38
        ≫ (idealIdealSchemeDef_4 π Z j.ker).subschemeι = a :=
      AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
    refine ⟨AlgebraicGeometry.IsClosedImmersion.lift
      (idealIdealSchemeDef_4 π Z j.ker).subschemeι a h_scheme_hyp_38, ?_, ?_⟩
    · have hfac : (AlgebraicGeometry.IsClosedImmersion.lift
          (idealIdealSchemeDef_4 π Z j.ker).subschemeι a h_scheme_hyp_38
          ≫ idealClosedDef j π Z) ≫ j = g ≫ j := by
        rw [Category.assoc, schemes_curves_eq_of_ideal_closed_lem_16, ← Category.assoc, h_closed_hyp_22, h_step_hyp_46132]
      exact (cancel_mono j).mp hfac
    · intro y hy
      have h1 : (y ≫ (idealIdealSchemeDef_4 π Z j.ker).subschemeι) ≫ π = g ≫ j := by
        rw [Category.assoc, ← schemes_curves_eq_of_ideal_closed_lem_16, ← Category.assoc, hy]
      have h2 : ((AlgebraicGeometry.IsClosedImmersion.lift
          (idealIdealSchemeDef_4 π Z j.ker).subschemeι a h_scheme_hyp_38)
          ≫ (idealIdealSchemeDef_4 π Z j.ker).subschemeι) ≫ π = g ≫ j := by
        rw [h_closed_hyp_22, h_step_hyp_46132]
      have h3 := h.inj_eq_of_mvpoly_poly_lem h_step_hyp_30466 h1 h2
      exact (cancel_mono (idealIdealSchemeDef_4 π Z j.ker).subschemeι).mp h3

theorem schemes_curves_prop_of_ideal_scheme_lem_236 {X X₁ : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (h : SchemesCurvesNs742 π Z) : AlgebraicGeometry.IsLocallyNoetherian X₁ := by
  have : AlgebraicGeometry.IsProper π := schemes_curves_eq_lem_3982 X X₁ π Z h
  exact AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian π

theorem schemes_curves_eq_lem_3930 : SchemesCurvesNs810.{u} := by
  intro X X₁ S hX j hj π Z hπ _
  have := hX
  have := hj
  have := schemes_curves_prop_of_ideal_scheme_lem_236 π Z hπ
  exact ⟨idealClosedDef j π Z, schemes_curves_eq_of_ideal_closed_lem_16 j π Z,
    schemes_curves_prop_of_ideal_closed_lem_46 j π Z hπ⟩

theorem schemes_curves_prop_of_ideal_closed_lem_10 {X X₁ S T : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (hπ : SchemesCurvesNs742 π Z)
    (ι : T ⟶ X₁) [AlgebraicGeometry.IsClosedImmersion ι]
    (hι : ι.ker = idealIdealSchemeDef_4 π Z j.ker) (ψ : T ⟶ S)
    (hψ : ψ ≫ j = ι ≫ π) :
    SchemesCurvesNs742 ψ (Z.comap j) := by
  have h_scheme_hyp_38 : Scheme.Hom.ker (idealIdealSchemeDef_4 π Z j.ker).subschemeι = Scheme.Hom.ker ι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hι]
  have hu : AlgebraicGeometry.IsClosedImmersion.lift
      (idealIdealSchemeDef_4 π Z j.ker).subschemeι ι (le_of_eq h_scheme_hyp_38)
      ≫ (idealIdealSchemeDef_4 π Z j.ker).subschemeι = ι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have core_arithmetic_eq_lem_15176 : AlgebraicGeometry.IsClosedImmersion.lift ι
      (idealIdealSchemeDef_4 π Z j.ker).subschemeι (le_of_eq h_scheme_hyp_38.symm) ≫ ι
      = (idealIdealSchemeDef_4 π Z j.ker).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift
      (idealIdealSchemeDef_4 π Z j.ker).subschemeι ι (le_of_eq h_scheme_hyp_38)) := by
    refine ⟨AlgebraicGeometry.IsClosedImmersion.lift ι
      (idealIdealSchemeDef_4 π Z j.ker).subschemeι (le_of_eq h_scheme_hyp_38.symm), ?_, ?_⟩
    · refine (cancel_mono ι).mp ?_
      rw [Category.assoc, core_arithmetic_eq_lem_15176, hu, Category.id_comp]
    · refine (cancel_mono (idealIdealSchemeDef_4 π Z j.ker).subschemeι).mp ?_
      rw [Category.assoc, hu, core_arithmetic_eq_lem_15176, Category.id_comp]
  refine schemes_curves_prop_of_ideal_scheme_lem_88 ψ (idealClosedDef j π Z)
    (AlgebraicGeometry.IsClosedImmersion.lift
      (idealIdealSchemeDef_4 π Z j.ker).subschemeι ι (le_of_eq h_scheme_hyp_38)) ?_ (Z.comap j)
    (schemes_curves_prop_of_ideal_closed_lem_46 j π Z hπ)
  refine (cancel_mono j).mp ?_
  rw [Category.assoc, schemes_curves_eq_of_ideal_closed_lem_16, ← Category.assoc, hu, hψ]

theorem schemes_curves_prop_of_ideal_scheme_lem_520 {W : Scheme.{u}} (J : W.IdealSheafData) (matrix_eq_zero_lem_168 : J = ⊤) :
    SchemesCurvesNs742 (𝟙 W) J := by
  subst matrix_eq_zero_lem_168
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_id]
    exact ideal_prop_of_scheme_lem_4 W
  · intro V g hg
    refine ⟨g, Category.comp_id g, ?_⟩
    intro y hy
    rw [Category.comp_id] at hy
    exact hy

end SchemesCurvesNs936

end
