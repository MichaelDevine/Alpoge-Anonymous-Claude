import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemesCurvesNs936

variable {Y : Scheme.{u}}

private theorem schemes_curves_eq_of_ideal_scheme_lem_992 {Y' : Scheme.{u}} (F G : Y'.IdealSheafData)
    (U : Y'.affineOpens) : (F * G).ideal U = F.ideal U * G.ideal U := rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_658 {Y' : Scheme.{u}} (F : Y'.IdealSheafData) (n : ℕ)
    (U : Y'.affineOpens) : (F ^ n).ideal U = F.ideal U ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, schemes_curves_eq_of_ideal_scheme_lem_992, ih]

theorem SchemesCurvesNs714.pow {F : Y.IdealSheafData} (hF : SchemesCurvesNs714 F) (n : ℕ) :
    SchemesCurvesNs714 (F ^ n) := by
  unfold SchemesCurvesNs714 at hF ⊢
  intro x
  obtain ⟨U, f, hxU, hf, h_step_hyp_61286⟩ := hF x
  refine ⟨U, f ^ n, hxU, pow_mem hf n, ?_⟩
  rw [schemes_curves_eq_of_ideal_scheme_lem_658, h_step_hyp_61286, Ideal.span_singleton_pow]

private theorem schemes_curves_le_of_ideal_scheme_lem_182 {Y : Scheme.{u}} {I J : Y.IdealSheafData}
    (H : ∀ U : Y.affineOpens, I.ideal U ≤ J.ideal U) : I ≤ J := H

private theorem schemes_curves_le_of_ideal_scheme_lem_114 {Y : Scheme.{u}} {F J J' : Y.IdealSheafData}
    (h : F * J ≤ F * J') (W : Y.affineOpens) :
    F.ideal W * J.ideal W ≤ F.ideal W * J'.ideal W := h W

private theorem ideal_exists_of_scheme_lem_4 {Y : Scheme.{u}} {F : Y.IdealSheafData}
    (hF : SchemesCurvesNs714 F) (x : Y) :
    ∃ (W : Y.affineOpens) (t : Γ(Y, (W : Y.Opens))), x ∈ (W : Y.Opens) ∧
      t ∈ nonZeroDivisors Γ(Y, (W : Y.Opens)) ∧ F.ideal W = Ideal.span {t} := by
  unfold SchemesCurvesNs714 at hF
  exact hF x

private theorem schemes_curves_mem_of_ideal_lem_106 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (r : R) [IsLocalization.Away r S] (I : Ideal R) (x : R)
    (hx : algebraMap R S x ∈ Ideal.map (algebraMap R S) I) : ∃ n : ℕ, r ^ n * x ∈ I := by
  rw [IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers r) (S := S)] at hx
  obtain ⟨w, hy⟩ := hx
  rw [← map_mul] at hy
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := Submonoid.powers r) (S := S)).mp hy
  obtain ⟨p, hp⟩ : ∃ p : ℕ, r ^ p = (c : R) := c.2
  obtain ⟨q, hq⟩ : ∃ q : ℕ, r ^ q = (w.2 : R) := w.2.2
  refine ⟨p + q, ?_⟩
  have h2 : r ^ (p + q) * x = (c : R) * (w.1 : R) := by
    rw [pow_add, hp, hq, ← hc]; ring
  rw [h2]
  exact I.mul_mem_left _ w.1.2

private theorem schemes_curves_le_of_ideal_scheme_lem_188 {Y : Scheme.{u}} {F J J' : Y.IdealSheafData}
    (h : F * J ≤ F * J') (W : Y.affineOpens) (t : Γ(Y, (W : Y.Opens)))
    (h_le_hyp_1532 : F.ideal W = Ideal.span {t}) (ht : t ∈ nonZeroDivisors Γ(Y, (W : Y.Opens))) :
    J.ideal W ≤ J'.ideal W := by
  intro b hb
  have h1 : t * b ∈ F.ideal W * J.ideal W := by
    rw [h_le_hyp_1532]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hb
  have h2 : t * b ∈ F.ideal W * J'.ideal W := schemes_curves_le_of_ideal_scheme_lem_114 h W h1
  rw [h_le_hyp_1532, Ideal.mem_span_singleton_mul] at h2
  obtain ⟨j, hj, h_le_hyp_13486⟩ := h2
  have h3 : (b - j) * t = 0 := by
    rw [sub_mul, mul_comm b t, mul_comm j t, h_le_hyp_13486, sub_self]
  have h4 : b = j := eq_of_sub_eq_zero ((mem_nonZeroDivisors_iff.mp ht).2 (b - j) h3)
  rw [h4]
  exact hj

private theorem ideal_eq_of_scheme_lem_52 {Y : Scheme.{u}} {U : Y.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(Y, U))
    (h : ∀ x : Y, x ∈ U → ∃ f : s, x ∈ Y.basicOpen (f : Γ(Y, U))) :
    Ideal.span s = ⊤ := by
  rw [← IsAffineOpen.self_le_iSup_basicOpen_iff hU]
  intro x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr (h x hx)

theorem SchemesCurvesNs714.schemes_curves_le_of_ideal_lem_114 {F J J' : Y.IdealSheafData}
    (hF : SchemesCurvesNs714 F) (h : F * J ≤ F * J') : J ≤ J' := by
  refine schemes_curves_le_of_ideal_scheme_lem_182 fun U => ?_
  intro b hb
  have hU : IsAffineOpen (U : Y.Opens) := U.2
  have hcover :
      Ideal.span {g : Γ(Y, (U : Y.Opens)) | ∃ n : ℕ, g ^ n * b ∈ J'.ideal U} = ⊤ := by
    refine ideal_eq_of_scheme_lem_52 hU _ ?_
    intro x hx
    obtain ⟨V, t, hxV, h_step_hyp_18114, h_has_deriv_hyp_4⟩ := ideal_exists_of_scheme_lem_4 hF x
    have h_mem_hyp_3304 : x ∈ (U : Y.Opens) ⊓ (V : Y.Opens) := ⟨hx, hxV⟩
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter hU V.2 x h_mem_hyp_3304
    have h_step_hyp_19962 : Y.affineBasicOpen f = Y.affineBasicOpen g := Subtype.ext hfg
    have hcan : J.ideal (Y.affineBasicOpen f) ≤ J'.ideal (Y.affineBasicOpen f) := by
      rw [h_step_hyp_19962]
      refine schemes_curves_le_of_ideal_scheme_lem_188 h (Y.affineBasicOpen g)
        ((Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op).hom t) ?_ ?_
      · rw [← F.map_ideal_basicOpen V g, h_has_deriv_hyp_4, Ideal.map_span, Set.image_singleton]
        rfl
      · have := V.2.isLocalization_basicOpen g
        exact IsLocalization.nonZeroDivisors_le_comap (.powers g) Γ(Y, Y.basicOpen g) h_step_hyp_18114
    have h_step_hyp_63144 : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom b
        ∈ J.ideal (Y.affineBasicOpen f) := by
      rw [← J.map_ideal_basicOpen U f]
      exact Ideal.mem_map_of_mem _ hb
    have h_step_hyp_8334 : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom b
        ∈ Ideal.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom (J'.ideal U) := by
      have h_eq_hyp_9438 := hcan h_step_hyp_63144
      rwa [← J'.map_ideal_basicOpen U f] at h_eq_hyp_9438
    have := hU.isLocalization_basicOpen f
    obtain ⟨n, hn⟩ :=
      schemes_curves_mem_of_ideal_lem_106 (S := Γ(Y, Y.basicOpen f)) f (J'.ideal U) b h_step_hyp_8334
    exact ⟨⟨f, n, hn⟩, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (J'.ideal U) _ hcover b ?_
  intro r
  have hr : ∃ n : ℕ, (r : Γ(Y, (U : Y.Opens))) ^ n * b ∈ J'.ideal U := r.2
  obtain ⟨n, hn⟩ := hr
  exact ⟨n, by rw [smul_eq_mul]; exact hn⟩

theorem SchemesCurvesNs714.schemes_curves_eq_of_ideal_lem_188 {F J J' : Y.IdealSheafData}
    (hF : SchemesCurvesNs714 F) (h : F * J = F * J') : J = J' :=
  le_antisymm (hF.schemes_curves_le_of_ideal_lem_114 (le_of_eq h)) (hF.schemes_curves_le_of_ideal_lem_114 (le_of_eq h.symm))

private theorem schemes_curves_le_of_scheme_lem_54 (Z : Scheme.{u}) (x : Z) (W : Z.Opens)
    (hx : x ∈ W) : ∃ V : Z.affineOpens, x ∈ (V : Z.Opens) ∧ (V : Z.Opens) ≤ W := by
  obtain ⟨V, hV, hxV, hVW⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens hx
  exact ⟨⟨V, hV⟩, hxV, hVW⟩

private theorem schemes_curves_eq_of_scheme_lem_44 {X' Y' : Scheme.{u}} (f : X' ⟶ Y')
    [IsOpenImmersion f] (V : X'.Opens) :
    ((f ''ᵁ V : Y'.Opens) : Set Y') = f.base '' (V : Set X') := rfl

private theorem schemes_curves_eq_of_scheme_lem_800 {X' Y' : Scheme.{u}} (f : X' ⟶ Y') (V : Y'.Opens) :
    ((f ⁻¹ᵁ V : X'.Opens) : Set X') = f.base ⁻¹' (V : Set Y') := rfl

private theorem schemes_curves_eq_of_scheme_lem_542 {Y' : Scheme.{u}} (U : Y'.Opens) :
    Set.range U.ι.base = (U : Set Y') := U.range_ι

private theorem schemes_curves_le_of_scheme_lem_80 {Y' : Scheme.{u}} (U : Y'.Opens) (V : U.toScheme.Opens) :
    (U.ι ''ᵁ V : Y'.Opens) ≤ U := by
  intro z hz
  have hz' : z ∈ U.ι.base '' (V : Set U.toScheme) := hz
  obtain ⟨w, -, rfl⟩ := hz'
  have hr : U.ι.base w ∈ Set.range U.ι.base := Set.mem_range_self w
  rw [schemes_curves_eq_of_scheme_lem_542] at hr
  exact hr

private theorem schemes_curves_eq_of_scheme_lem_416 {Y' : Scheme.{u}} (U : Y'.Opens) (D : Y'.Opens)
    (hD : D ≤ U) : U.ι ''ᵁ (U.ι ⁻¹ᵁ D) = D := by
  apply TopologicalSpace.Opens.ext
  rw [schemes_curves_eq_of_scheme_lem_44, schemes_curves_eq_of_scheme_lem_800, Set.image_preimage_eq_inter_range,
    schemes_curves_eq_of_scheme_lem_542]
  exact Set.inter_eq_self_of_subset_left hD

private theorem schemes_curves_eq_of_scheme_lem {X' Y' : Scheme.{u}} (f : X' ⟶ Y') {U : Y'.Opens}
    {V : X'.Opens} (h : V ≤ f ⁻¹ᵁ U) (r : Γ(Y', U)) :
    X'.basicOpen ((f.appLE U V h).hom r) = V ⊓ f ⁻¹ᵁ (Y'.basicOpen r) := by
  have h1 : (f.appLE U V h).hom r
      = (X'.presheaf.map (homOfLE h).op).hom ((f.app U).hom r) := rfl
  rw [h1, Scheme.basicOpen_res, Scheme.preimage_basicOpen]

private noncomputable def schemeSchemeDef_36 {Y' : Scheme.{u}} (U : Y'.Opens)
    (V : U.toScheme.Opens) : Γ(Y', U.ι ''ᵁ V) ≅ Γ(U.toScheme, V) := U.ι.appIso V

private theorem schemes_curves_eq_of_scheme_lem_1108 {Y' : Scheme.{u}} (U : Y'.Opens) (V : U.toScheme.Opens) :
    (schemeSchemeDef_36 U V).hom
      = U.ι.appLE (U.ι ''ᵁ V) V (U.ι.preimage_image_eq V).ge :=
  Scheme.Hom.appIso_hom' U.ι V

private theorem schemes_curves_eq_of_scheme_lem_72 {X' Y' : Scheme.{u}} (f : X' ⟶ Y') {U₁ U₂ : Y'.Opens}
    (e : U₁ ≤ U₂) {V : X'.Opens} (h : V ≤ f ⁻¹ᵁ U₁) (h' : V ≤ f ⁻¹ᵁ U₂) :
    Y'.presheaf.map (homOfLE e).op ≫ f.appLE U₁ V h = f.appLE U₂ V h' :=
  Scheme.Hom.map_appLE f h (homOfLE e).op

theorem SchemesCurvesNs714.schemes_curves_prop_of_ideal_lem_88 {F : Y.IdealSheafData} (hF : SchemesCurvesNs714 F)
    (U : Y.Opens) : SchemesCurvesNs714 (F.comap U.ι) := by
  intro x
  obtain ⟨W, t, h_step_hyp_4652, ht, h_le_hyp_1532⟩ := hF (U.ι.base x)
  obtain ⟨V₀, h_step_hyp_14810, h_step_hyp_53970⟩ :=
    schemes_curves_le_of_scheme_lem_54 U.toScheme x (U.ι ⁻¹ᵁ (W : Y.Opens)) h_step_hyp_4652
  have h_step_hyp_26872 : IsAffineOpen (U.ι ''ᵁ (V₀ : U.toScheme.Opens)) :=
    V₀.2.image_of_isOpenImmersion U.ι
  have h_mem_hyp_820 : U.ι.base x ∈ U.ι ''ᵁ (V₀ : U.toScheme.Opens) := ⟨x, h_step_hyp_14810, rfl⟩
  obtain ⟨a, b, hab, hya⟩ :=
    exists_basicOpen_le_affine_inter W.2 h_step_hyp_26872 (U.ι.base x) ⟨h_step_hyp_4652, h_mem_hyp_820⟩
  have h_le_hyp_2048 : Y.basicOpen a ≤ U.ι ''ᵁ (V₀ : U.toScheme.Opens) := by
    rw [hab]
    exact Y.basicOpen_le b
  have h_step_hyp_40914 : Y.basicOpen a ≤ U := h_le_hyp_2048.trans (schemes_curves_le_of_scheme_lem_80 U (V₀ : U.toScheme.Opens))
  have h_step_hyp_6494 : Y.basicOpen a ≤ (W : Y.Opens) := Y.basicOpen_le a
  have h_step_hyp_14910 : U.ι ⁻¹ᵁ (Y.basicOpen a) ≤ (V₀ : U.toScheme.Opens) := by
    intro z hz
    have h2 : z ∈ U.ι ⁻¹ᵁ (U.ι ''ᵁ (V₀ : U.toScheme.Opens)) := h_le_hyp_2048 hz
    rwa [U.ι.preimage_image_eq] at h2
  have h_step_hyp_51860 : U.toScheme.basicOpen
      ((U.ι.appLE (W : Y.Opens) (V₀ : U.toScheme.Opens) h_step_hyp_53970).hom a)
      = U.ι ⁻¹ᵁ (Y.basicOpen a) := by
    rw [schemes_curves_eq_of_scheme_lem]
    exact inf_eq_right.mpr h_step_hyp_14910
  have h_step_hyp_1278 : IsAffineOpen (U.ι ⁻¹ᵁ (Y.basicOpen a)) := by
    rw [← h_step_hyp_51860]
    exact V₀.2.basicOpen _
  have h_step_hyp_6472 : U.ι ''ᵁ (U.ι ⁻¹ᵁ (Y.basicOpen a)) = Y.basicOpen a :=
    schemes_curves_eq_of_scheme_lem_416 U (Y.basicOpen a) h_step_hyp_40914
  have h_le_hyp_2804 : (U.ι ''ᵁ (U.ι ⁻¹ᵁ (Y.basicOpen a))) ≤ (W : Y.Opens) := by
    rw [h_step_hyp_6472]
    exact h_step_hyp_6494
  have h_le_hyp_660 : (U.ι ⁻¹ᵁ (Y.basicOpen a)) ≤ U.ι ⁻¹ᵁ (W : Y.Opens) := fun z hz => h_step_hyp_6494 hz
  refine ⟨⟨U.ι ⁻¹ᵁ (Y.basicOpen a), h_step_hyp_1278⟩,
    (U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) h_le_hyp_660).hom t, hya, ?_, ?_⟩
  · have := W.2.isLocalization_basicOpen a
    have ht' : (Y.presheaf.map (homOfLE h_step_hyp_6494).op).hom t
        ∈ nonZeroDivisors Γ(Y, Y.basicOpen a) :=
      IsLocalization.nonZeroDivisors_le_comap (.powers a) Γ(Y, Y.basicOpen a) ht
    have h_eq_hyp_5218 : Y.presheaf.map (homOfLE h_step_hyp_6494).op ≫ Y.presheaf.map (eqToHom h_step_hyp_6472).op ≫
        (schemeSchemeDef_36 U (U.ι ⁻¹ᵁ (Y.basicOpen a))).hom
        = U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) h_le_hyp_660 := by
      rw [schemes_curves_eq_of_scheme_lem_1108, ← Category.assoc, ← Functor.map_comp]
      have h3 : eqToHom h_step_hyp_6472 ≫ homOfLE h_step_hyp_6494 = homOfLE h_le_hyp_2804 := Subsingleton.elim _ _
      have h_eq_hyp_9622 : (homOfLE h_step_hyp_6494).op ≫ (eqToHom h_step_hyp_6472).op = (homOfLE h_le_hyp_2804).op := by
        rw [← op_comp, h3]
      rw [h_eq_hyp_9622]
      exact schemes_curves_eq_of_scheme_lem_72 U.ι h_le_hyp_2804 _ h_le_hyp_660
    have hfin : (U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) h_le_hyp_660).hom t
        = (schemeSchemeDef_36 U (U.ι ⁻¹ᵁ (Y.basicOpen a))).hom.hom
            ((Y.presheaf.map (eqToHom h_step_hyp_6472).op).hom
              ((Y.presheaf.map (homOfLE h_step_hyp_6494).op).hom t)) := by
      rw [← h_eq_hyp_5218]
      rfl
    rw [hfin]
    exact schemes_curves_mem_lem_52
      (Y.presheaf.mapIso (eqToIso h_step_hyp_6472).op ≪≫ schemeSchemeDef_36 U (U.ι ⁻¹ᵁ (Y.basicOpen a))) ht'
  · rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 F U.ι W
      ⟨U.ι ⁻¹ᵁ (Y.basicOpen a), h_step_hyp_1278⟩ h_le_hyp_660, h_le_hyp_1532, Ideal.map_span, Set.image_singleton]

theorem SchemesCurvesNs714.schemes_curves_le_of_ideal_scheme_lem_104 {F : Y.IdealSheafData}
    (hF : SchemesCurvesNs714 F) (U : Y.Opens) {J J' : U.toScheme.IdealSheafData}
    (h : F.comap U.ι * J ≤ F.comap U.ι * J') : J ≤ J' :=
  (hF.schemes_curves_prop_of_ideal_lem_88 U).schemes_curves_le_of_ideal_lem_114 h

theorem SchemesCurvesNs714.schemes_curves_eq_of_ideal_scheme_lem_1110 {F : Y.IdealSheafData}
    (hF : SchemesCurvesNs714 F) (U : Y.Opens) {J J' : U.toScheme.IdealSheafData}
    (h : F.comap U.ι * J = F.comap U.ι * J') : J = J' :=
  (hF.schemes_curves_prop_of_ideal_lem_88 U).schemes_curves_eq_of_ideal_lem_188 h

private theorem submodule_mem_of_ideal_lem {R : Type*} [CommRing R] (I : Ideal R) (s : Set R)
    (x : R) (h : ∀ g ∈ s, x * g ∈ I) : x ∈ I.colon (Submodule.span R s) := by
  refine Submodule.mem_colon.2 ?_
  intro p hp
  rw [smul_eq_mul]
  induction hp using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => rw [mul_zero]; exact zero_mem I
  | add y z _ _ ihy ihz => rw [mul_add]; exact add_mem ihy ihz
  | smul c y _ ih =>
    rw [smul_eq_mul, ← mul_assoc, mul_comm x c, mul_assoc]
    exact I.mul_mem_left c ih

private theorem ideal_eq_lem_20 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] (I J : Ideal R) (matrix_eq_zero_lem_168 : J.FG) :
    Ideal.map (algebraMap R S) (I.colon J) =
      (Ideal.map (algebraMap R S) I).colon (Ideal.map (algebraMap R S) J) := by
  refine le_antisymm ?_ ?_
  · have hsub : Ideal.map (algebraMap R S) (I.colon J) * Ideal.map (algebraMap R S) J ≤
        Ideal.map (algebraMap R S) I := by
      rw [← Ideal.map_mul]
      refine Ideal.map_mono (Ideal.mul_le.2 ?_)
      intro a ha b hb
      have ha' := Submodule.mem_colon.mp ha b hb
      rwa [smul_eq_mul] at ha'
    intro z hz
    refine Submodule.mem_colon.2 ?_
    intro p hp
    rw [smul_eq_mul]
    exact hsub (Ideal.mul_mem_mul hz hp)
  · intro b hb
    obtain ⟨s, hs⟩ := matrix_eq_zero_lem_168
    obtain ⟨w, hab⟩ := IsLocalization.surj (M := Submonoid.powers r) b
    have key : ∀ g ∈ (s : Set R), ∃ n : ℕ, r ^ n * (w.1 * g) ∈ I := by
      intro g hg
      have h_step_hyp_36114 : g ∈ J := by
        rw [← hs]; exact Submodule.subset_span hg
      have h1 := Submodule.mem_colon.mp hb (algebraMap R S g) (Ideal.mem_map_of_mem _ h_step_hyp_36114)
      rw [smul_eq_mul] at h1
      have h2 : algebraMap R S (w.1 * g) ∈ Ideal.map (algebraMap R S) I := by
        have heq : algebraMap R S (w.1 * g) =
            b * algebraMap R S g * algebraMap R S (w.2 : R) := by
          rw [map_mul, ← hab]; ring
        rw [heq]
        exact Ideal.mul_mem_right _ _ h1
      exact schemes_curves_mem_of_ideal_lem_106 r I (w.1 * g) h2
    choose! n hn using key
    have h_step_hyp_62530 : r ^ (s.sup n) * w.1 ∈ I.colon J := by
      rw [← hs]
      refine submodule_mem_of_ideal_lem I (↑s) (r ^ (s.sup n) * w.1) ?_
      intro g hg
      have hle : n g ≤ s.sup n := Finset.le_sup (Finset.mem_coe.mp hg)
      have hg' := hn g hg
      have deriv_coeff_nat_deg_le_lem_6 : r ^ (s.sup n - n g) * r ^ (n g) = r ^ (s.sup n) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have core_arithmetic_eq_of_has_deriv_lem_2 : r ^ (s.sup n) * w.1 * g = r ^ (s.sup n - n g) * (r ^ (n g) * (w.1 * g)) := by
        rw [← deriv_coeff_nat_deg_le_lem_6]; ring
      rw [core_arithmetic_eq_of_has_deriv_lem_2]
      exact I.mul_mem_left _ hg'
    have hmem : r ^ (s.sup n) * (w.2 : R) ∈ Submonoid.powers r :=
      mul_mem (pow_mem (Submonoid.mem_powers r) _) w.2.2
    have hunit : IsUnit (algebraMap R S (r ^ (s.sup n) * (w.2 : R))) :=
      IsLocalization.map_units (M := Submonoid.powers r) S
        ⟨r ^ (s.sup n) * (w.2 : R), hmem⟩
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hunit.exists_right_inv
    have hb2 : b * algebraMap R S (r ^ (s.sup n) * (w.2 : R)) ∈
        Ideal.map (algebraMap R S) (I.colon J) := by
      have heq : b * algebraMap R S (r ^ (s.sup n) * (w.2 : R)) =
          algebraMap R S (r ^ (s.sup n) * w.1) := by
        rw [map_mul, map_mul, ← hab]; ring
      rw [heq]
      exact Ideal.mem_map_of_mem _ h_step_hyp_62530
    have hbv := Ideal.mul_mem_right v (Ideal.map (algebraMap R S) (I.colon J)) hb2
    rw [mul_assoc, core_arithmetic_eq_lem_15176, mul_one] at hbv
    exact hbv

theorem ideal_eq_lem_414 [IsLocallyNoetherian Y]
    (I' F : Y.IdealSheafData) (U : Y.affineOpens) (f : Γ(Y, U)) :
    Ideal.map (CommRingCat.Hom.hom (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op))
        ((I'.ideal U).colon (F.ideal U)) =
      (I'.ideal (Y.affineBasicOpen f)).colon (F.ideal (Y.affineBasicOpen f)) := by
  have := IsLocallyNoetherian.component_noetherian U
  have : IsLocalization.Away f Γ(Y, Y.basicOpen f) := U.2.isLocalization_basicOpen f
  have key := ideal_eq_lem_20 (S := Γ(Y, Y.basicOpen f)) f (I'.ideal U) (F.ideal U)
    (IsNoetherian.noetherian (F.ideal U))
  rw [← I'.map_ideal_basicOpen U f, ← F.map_ideal_basicOpen U f]
  exact key

def idealIdealDef_34 [IsLocallyNoetherian Y] (I' F : Y.IdealSheafData) :
    Y.IdealSheafData where
  ideal U := (I'.ideal U).colon (F.ideal U)
  map_ideal_basicOpen := ideal_eq_lem_414 I' F

@[simp]
theorem schemes_curves_eq_of_ideal_lem_384 [IsLocallyNoetherian Y] (I' F : Y.IdealSheafData)
    (U : Y.affineOpens) :
    (idealIdealDef_34 I' F).ideal U = (I'.ideal U).colon (F.ideal U) :=
  rfl

private theorem schemes_curves_eq_of_ideal_lem_118 {R : Type*} [CommRing R] {P J : Ideal R}
    (hP : ∃ f : R, P = Ideal.span {f}) (matrix_eq_zero_lem_168 : J ≤ P) : P * J.colon P = J := by
  obtain ⟨f, rfl⟩ := hP
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro a ha b hb
    have hb' := Submodule.mem_colon.mp hb a ha
    rw [smul_eq_mul] at hb'
    rw [mul_comm a b]
    exact hb'
  · intro y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (matrix_eq_zero_lem_168 hy)
    have hc : c ∈ J.colon (Ideal.span {f}) := by
      refine Submodule.mem_colon.2 ?_
      intro p hp
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      rw [smul_eq_mul]
      have core_arithmetic_eq_of_has_deriv_lem_2 : c * (d * f) = d * (c * f) := by ring
      rw [core_arithmetic_eq_of_has_deriv_lem_2]
      exact J.mul_mem_left d hy
    have hmem := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) hc
    rwa [mul_comm f c] at hmem

private theorem ideal_eq_of_scheme_lem_38 {Y' : Scheme.{u}} (F : Y'.IdealSheafData)
    {W W' : Y'.affineOpens} (hW : W = W')
    (h : ∃ f : Γ(Y', W'), F.ideal W' = Ideal.span {f}) :
    ∃ f : Γ(Y', W), F.ideal W = Ideal.span {f} := by
  subst hW
  exact h

private theorem ideal_eq_of_scheme_lem_10 {Y' : Scheme.{u}} (F : Y'.IdealSheafData)
    (hF : SchemesCurvesNs714 F) (U : Y'.affineOpens) (y : Y')
    (hy : y ∈ (U : Y'.Opens)) :
    ∃ g : Γ(Y', U), y ∈ Y'.basicOpen g ∧
      ∃ f : Γ(Y', Y'.affineBasicOpen g), F.ideal (Y'.affineBasicOpen g) = Ideal.span {f} := by
  obtain ⟨V, polynomial_rings_eq_lem_1896, hyV, h_cont_hyp_40, h_step_hyp_47076⟩ := hF y
  obtain ⟨g, h, heq, hyg⟩ := exists_basicOpen_le_affine_inter U.2 V.2 y ⟨hy, hyV⟩
  refine ⟨g, hyg, ?_⟩
  have h_step_hyp_25074 : Y'.affineBasicOpen g = Y'.affineBasicOpen h := Subtype.ext heq
  refine ideal_eq_of_scheme_lem_38 F h_step_hyp_25074 ?_
  have mvpoly_poly_coeff_eq_lem_106 := F.map_ideal_basicOpen V h
  rw [h_step_hyp_47076, Ideal.map_span, Set.image_singleton] at mvpoly_poly_coeff_eq_lem_106
  exact ⟨_, mvpoly_poly_coeff_eq_lem_106.symm⟩

private theorem ideal_eq_of_scheme_lem_62 {Y' : Scheme.{u}} (U : Y'.affineOpens)
    (T : Set Γ(Y', U))
    (hcov : ∀ y : Y', y ∈ (U : Y'.Opens) → ∃ g ∈ T, y ∈ Y'.basicOpen g) :
    Ideal.span T = ⊤ := by
  refine ideal_eq_of_scheme_lem_52 U.2 T ?_
  intro y hy
  obtain ⟨g, h_eq_hyp_538, hyg⟩ := hcov y hy
  exact ⟨⟨g, h_eq_hyp_538⟩, hyg⟩

private theorem schemes_curves_mem_of_ideal_scheme_lem_18 {Y' : Scheme.{u}} [IsLocallyNoetherian Y']
    (F I' : Y'.IdealSheafData) (h_ideal_le_hyp_12 : ∀ U : Y'.affineOpens, I'.ideal U ≤ F.ideal U)
    (U : Y'.affineOpens) (x : Γ(Y', U)) (hx : x ∈ I'.ideal U) (g : Γ(Y', U))
    (f : Γ(Y', Y'.affineBasicOpen g))
    (hf : F.ideal (Y'.affineBasicOpen g) = Ideal.span {f}) :
    ∃ n : ℕ, g ^ n * x ∈ F.ideal U * (I'.ideal U).colon (F.ideal U) := by
  have : IsLocalization.Away g Γ(Y', Y'.basicOpen g) := U.2.isLocalization_basicOpen g
  have h1 : Ideal.map (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op))
      (F.ideal U * (I'.ideal U).colon (F.ideal U)) = I'.ideal (Y'.affineBasicOpen g) := by
    rw [Ideal.map_mul, F.map_ideal_basicOpen U g,
      ideal_eq_lem_414 I' F U g]
    exact schemes_curves_eq_of_ideal_lem_118 ⟨f, hf⟩ (h_ideal_le_hyp_12 (Y'.affineBasicOpen g))
  have h2 : (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op)) x ∈
      Ideal.map (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op))
        (F.ideal U * (I'.ideal U).colon (F.ideal U)) := by
    rw [h1, ← I'.map_ideal_basicOpen U g]
    exact Ideal.mem_map_of_mem _ hx
  have h3 : algebraMap Γ(Y', U) Γ(Y', Y'.basicOpen g) x ∈
      Ideal.map (algebraMap Γ(Y', U) Γ(Y', Y'.basicOpen g))
        (F.ideal U * (I'.ideal U).colon (F.ideal U)) := h2
  exact schemes_curves_mem_of_ideal_lem_106 g _ x h3

theorem SchemesCurvesNs714.schemes_curves_eq_of_ideal_lem_152 [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : SchemesCurvesNs714 F) (hI : I' ≤ F) :
    F * idealIdealDef_34 I' F = I' := by
  have h_ideal_le_hyp_12 : ∀ U : Y.affineOpens, I'.ideal U ≤ F.ideal U := fun U => hI U
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [schemes_curves_eq_of_ideal_scheme_lem_992, schemes_curves_eq_of_ideal_lem_384]
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro a ha b hb
    have hb' := Submodule.mem_colon.mp hb a ha
    rw [smul_eq_mul] at hb'
    rw [mul_comm a b]
    exact hb'
  · intro x hx
    have h_mem_hyp_2074 : Ideal.span {g : Γ(Y, U) | ∃ f : Γ(Y, Y.affineBasicOpen g),
        F.ideal (Y.affineBasicOpen g) = Ideal.span {f}} = ⊤ := by
      refine ideal_eq_of_scheme_lem_62 U _ ?_
      intro y hy
      obtain ⟨g, hyg, hfg⟩ := ideal_eq_of_scheme_lem_10 F hF U y hy
      exact ⟨g, hfg, hyg⟩
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ h_mem_hyp_2074 x ?_
    intro r
    have hr : ∃ f : Γ(Y, Y.affineBasicOpen (r : Γ(Y, U))),
        F.ideal (Y.affineBasicOpen (r : Γ(Y, U))) = Ideal.span {f} := r.2
    obtain ⟨f, hf⟩ := hr
    obtain ⟨n, hn⟩ := schemes_curves_mem_of_ideal_scheme_lem_18 F I' h_ideal_le_hyp_12 U x hx (r : Γ(Y, U)) f hf
    exact ⟨n, by rw [smul_eq_mul]; exact hn⟩

theorem SchemesCurvesNs714.abelian_heights_exists_lem_114 [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : SchemesCurvesNs714 F) (hI : I' ≤ F) :
    ∃ J : Y.IdealSheafData, F * J = I' :=
  ⟨idealIdealDef_34 I' F, hF.schemes_curves_eq_of_ideal_lem_152 hI⟩

theorem SchemesCurvesNs714.ideal_eq_lem_204 [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : SchemesCurvesNs714 F) (hI : I' ≤ F) :
    ∃! J : Y.IdealSheafData, F * J = I' := by
  refine ⟨idealIdealDef_34 I' F, hF.schemes_curves_eq_of_ideal_lem_152 hI, ?_⟩
  intro J matrix_eq_zero_lem_168
  exact hF.schemes_curves_eq_of_ideal_lem_188 (matrix_eq_zero_lem_168.trans (hF.schemes_curves_eq_of_ideal_lem_152 hI).symm)

variable {X X₁ : Scheme.{u}}

theorem schemes_curves_le_of_ideal_lem_94 (π : X₁ ⟶ X) {Z I : X.IdealSheafData} {n : ℕ}
    (hI : I ≤ Z ^ n) : I.comap π ≤ idealIdealSchemeDef_24 π Z ^ n := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_404, ← AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36]
  apply AlgebraicGeometry.Scheme.IdealSheafData.comap_mono
  exact hI

theorem ideal_eq_lem_166 [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (IsConvexMeasureExistsPred82 : SchemesCurvesNs714 (idealIdealSchemeDef_24 π Z))
    (hI : I ≤ Z ^ n) :
    ∃! J : X₁.IdealSheafData, idealIdealSchemeDef_24 π Z ^ n * J = I.comap π :=
  (IsConvexMeasureExistsPred82.pow n).ideal_eq_lem_204 (schemes_curves_le_of_ideal_lem_94 π hI)

theorem ideal_eq_lem_192 [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : SchemesCurvesNs742 π Z) (hI : I ≤ Z ^ n) :
    ∃! J : X₁.IdealSheafData, idealIdealSchemeDef_24 π Z ^ n * J = I.comap π := by
  have IsConvexMeasureExistsPred82 : SchemesCurvesNs714 (idealIdealSchemeDef_24 π Z) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_404]
    exact hπ.1
  exact ideal_eq_lem_166 π Z I n IsConvexMeasureExistsPred82 hI

def idealIdealDef_22 [IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z I : X.IdealSheafData)
    (n : ℕ) (h_step_hyp_32240 : SchemesCurvesNs742 π Z) (_hI : I ≤ Z ^ n) : X₁.IdealSheafData :=
  idealIdealDef_34 (I.comap π) (idealIdealSchemeDef_24 π Z ^ n)

theorem schemes_curves_eq_of_ideal_lem_138 [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : SchemesCurvesNs742 π Z) (hI : I ≤ Z ^ n) :
    idealIdealSchemeDef_24 π Z ^ n * idealIdealDef_22 π Z I n hπ hI = I.comap π := by
  have IsConvexMeasureExistsPred82 : SchemesCurvesNs714 (idealIdealSchemeDef_24 π Z) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_404]
    exact hπ.1
  have hle : I.comap π ≤ idealIdealSchemeDef_24 π Z ^ n := schemes_curves_le_of_ideal_lem_94 π hI
  exact (IsConvexMeasureExistsPred82.pow n).schemes_curves_eq_of_ideal_lem_152 hle

theorem schemes_curves_eq_of_ideal_lem_38 [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : SchemesCurvesNs742 π Z) (hI : I ≤ Z ^ n)
    (J : X₁.IdealSheafData) (matrix_eq_zero_lem_168 : idealIdealSchemeDef_24 π Z ^ n * J = I.comap π) :
    J = idealIdealDef_22 π Z I n hπ hI :=
  (ideal_eq_lem_192 π Z I n hπ hI).unique matrix_eq_zero_lem_168
    (schemes_curves_eq_of_ideal_lem_138 π Z I n hπ hI)

theorem schemes_curves_prop_of_ideal_lem_340 [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (hπ : SchemesCurvesNs742 π Z) (hI : I ≤ Z) :
    IsIdealSchemePropPred14 π Z I (idealIdealDef_22 π Z I 1 hπ (by simpa using hI)) := by
  have h := schemes_curves_eq_of_ideal_lem_138 π Z I 1 hπ (by simpa using hI)
  rw [pow_one] at h
  exact h

theorem ideal_prop_lem_2 [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (hπ : SchemesCurvesNs742 π Z) (hI : I ≤ Z) :
    ∃! J : X₁.IdealSheafData, IsIdealSchemePropPred14 π Z I J := by
  have hI1 : I ≤ Z ^ 1 := by
    rw [pow_one]
    exact hI
  have h := ideal_eq_lem_192 π Z I 1 hπ hI1
  rw [pow_one] at h
  exact h

end SchemesCurvesNs936

end
