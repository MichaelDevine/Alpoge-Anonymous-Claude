import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace AuxNs6572

variable {Y : Scheme.{u}}

private theorem eq_of_scheme_sheaf_lem_341 {Y' : Scheme.{u}} (F G : Y'.IdealSheafData)
    (U : Y'.affineOpens) : (F * G).ideal U = F.ideal U * G.ideal U := rfl

private theorem eq_of_scheme_sheaf_lem_225 {Y' : Scheme.{u}} (F : Y'.IdealSheafData) (n : ℕ)
    (U : Y'.affineOpens) : (F ^ n).ideal U = F.ideal U ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, eq_of_scheme_sheaf_lem_341, ih]

theorem AuxNs5008.pow {F : Y.IdealSheafData} (hF : AuxNs5008 F) (n : ℕ) :
    AuxNs5008 (F ^ n) := by
  unfold AuxNs5008 at hF ⊢
  intro x
  obtain ⟨U, f, hxU, hf, h_step_54226⟩ := hF x
  refine ⟨U, f ^ n, hxU, pow_mem hf n, ?_⟩
  rw [eq_of_scheme_sheaf_lem_225, h_step_54226, Ideal.span_singleton_pow]

private theorem le_of_scheme_sheaf_lem_96 {Y : Scheme.{u}} {I J : Y.IdealSheafData}
    (H : ∀ U : Y.affineOpens, I.ideal U ≤ J.ideal U) : I ≤ J := H

private theorem le_of_scheme_sheaf_lem_63 {Y : Scheme.{u}} {F J J' : Y.IdealSheafData}
    (h : F * J ≤ F * J') (W : Y.affineOpens) :
    F.ideal W * J.ideal W ≤ F.ideal W * J'.ideal W := h W

private theorem ideal_eq_of_scheme_sheaf_lem_11 {Y : Scheme.{u}} {F : Y.IdealSheafData}
    (hF : AuxNs5008 F) (x : Y) :
    ∃ (W : Y.affineOpens) (t : Γ(Y, (W : Y.Opens))), x ∈ (W : Y.Opens) ∧
      t ∈ nonZeroDivisors Γ(Y, (W : Y.Opens)) ∧ F.ideal W = Ideal.span {t} := by
  unfold AuxNs5008 at hF
  exact hF x

private theorem mem_of_ideal_localization_lem_5 {R S : Type*} [CommRing R] [CommRing S]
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

private theorem le_of_scheme_sheaf_lem_99 {Y : Scheme.{u}} {F J J' : Y.IdealSheafData}
    (h : F * J ≤ F * J') (W : Y.affineOpens) (t : Γ(Y, (W : Y.Opens)))
    (h_step_5656 : F.ideal W = Ideal.span {t}) (ht : t ∈ nonZeroDivisors Γ(Y, (W : Y.Opens))) :
    J.ideal W ≤ J'.ideal W := by
  intro b hb
  have h1 : t * b ∈ F.ideal W * J.ideal W := by
    rw [h_step_5656]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hb
  have h2 : t * b ∈ F.ideal W * J'.ideal W := le_of_scheme_sheaf_lem_63 h W h1
  rw [h_step_5656, Ideal.mem_span_singleton_mul] at h2
  obtain ⟨j, hj, h_step_48618⟩ := h2
  have h3 : (b - j) * t = 0 := by
    rw [sub_mul, mul_comm b t, mul_comm j t, h_step_48618, sub_self]
  have h4 : b = j := eq_of_sub_eq_zero ((mem_nonZeroDivisors_iff.mp ht).2 (b - j) h3)
  rw [h4]
  exact hj

private theorem ideal_eq_of_scheme_lem_2 {Y : Scheme.{u}} {U : Y.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(Y, U))
    (h : ∀ x : Y, x ∈ U → ∃ f : s, x ∈ Y.basicOpen (f : Γ(Y, U))) :
    Ideal.span s = ⊤ := by
  rw [← IsAffineOpen.self_le_iSup_basicOpen_iff hU]
  intro x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr (h x hx)

theorem AuxNs5008.le_of_sheaf_lem_25 {F J J' : Y.IdealSheafData}
    (hF : AuxNs5008 F) (h : F * J ≤ F * J') : J ≤ J' := by
  refine le_of_scheme_sheaf_lem_96 fun U => ?_
  intro b hb
  have hU : IsAffineOpen (U : Y.Opens) := U.2
  have hcover :
      Ideal.span {g : Γ(Y, (U : Y.Opens)) | ∃ n : ℕ, g ^ n * b ∈ J'.ideal U} = ⊤ := by
    refine ideal_eq_of_scheme_lem_2 hU _ ?_
    intro x hx
    obtain ⟨V, t, hxV, h_step_16013, h_step_14620⟩ := ideal_eq_of_scheme_sheaf_lem_11 hF x
    have h_step_42978 : x ∈ (U : Y.Opens) ⊓ (V : Y.Opens) := ⟨hx, hxV⟩
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter hU V.2 x h_step_42978
    have h_step_17657 : Y.affineBasicOpen f = Y.affineBasicOpen g := Subtype.ext hfg
    have hcan : J.ideal (Y.affineBasicOpen f) ≤ J'.ideal (Y.affineBasicOpen f) := by
      rw [h_step_17657]
      refine le_of_scheme_sheaf_lem_99 h (Y.affineBasicOpen g)
        ((Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op).hom t) ?_ ?_
      · rw [← F.map_ideal_basicOpen V g, h_step_14620, Ideal.map_span, Set.image_singleton]
        rfl
      · have := V.2.isLocalization_basicOpen g
        exact IsLocalization.nonZeroDivisors_le_comap (.powers g) Γ(Y, Y.basicOpen g) h_step_16013
    have h_step_55926 : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom b
        ∈ J.ideal (Y.affineBasicOpen f) := by
      rw [← J.map_ideal_basicOpen U f]
      exact Ideal.mem_map_of_mem _ hb
    have h_step_7323 : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom b
        ∈ Ideal.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom (J'.ideal U) := by
      have h_step_53881 := hcan h_step_55926
      rwa [← J'.map_ideal_basicOpen U f] at h_step_53881
    have := hU.isLocalization_basicOpen f
    obtain ⟨n, hn⟩ :=
      mem_of_ideal_localization_lem_5 (S := Γ(Y, Y.basicOpen f)) f (J'.ideal U) b h_step_7323
    exact ⟨⟨f, n, hn⟩, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (J'.ideal U) _ hcover b ?_
  intro r
  have hr : ∃ n : ℕ, (r : Γ(Y, (U : Y.Opens))) ^ n * b ∈ J'.ideal U := r.2
  obtain ⟨n, hn⟩ := hr
  exact ⟨n, by rw [smul_eq_mul]; exact hn⟩

theorem AuxNs5008.aux_eq_lem_5972 {F J J' : Y.IdealSheafData}
    (hF : AuxNs5008 F) (h : F * J = F * J') : J = J' :=
  le_antisymm (hF.le_of_sheaf_lem_25 (le_of_eq h)) (hF.le_of_sheaf_lem_25 (le_of_eq h.symm))

private theorem le_of_scheme_lem_35 (Z : Scheme.{u}) (x : Z) (W : Z.Opens)
    (hx : x ∈ W) : ∃ V : Z.affineOpens, x ∈ (V : Z.Opens) ∧ (V : Z.Opens) ≤ W := by
  obtain ⟨V, hV, hxV, hVW⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens hx
  exact ⟨⟨V, hV⟩, hxV, hVW⟩

private theorem eq_of_scheme_lem_25 {X' Y' : Scheme.{u}} (f : X' ⟶ Y')
    [IsOpenImmersion f] (V : X'.Opens) :
    ((f ''ᵁ V : Y'.Opens) : Set Y') = f.base '' (V : Set X') := rfl

private theorem eq_of_scheme_lem_363 {X' Y' : Scheme.{u}} (f : X' ⟶ Y') (V : Y'.Opens) :
    ((f ⁻¹ᵁ V : X'.Opens) : Set X') = f.base ⁻¹' (V : Set Y') := rfl

private theorem eq_of_scheme_lem_249 {Y' : Scheme.{u}} (U : Y'.Opens) :
    Set.range U.ι.base = (U : Set Y') := U.range_ι

private theorem le_of_scheme_lem_54 {Y' : Scheme.{u}} (U : Y'.Opens) (V : U.toScheme.Opens) :
    (U.ι ''ᵁ V : Y'.Opens) ≤ U := by
  intro z hz
  have hz' : z ∈ U.ι.base '' (V : Set U.toScheme) := hz
  obtain ⟨w, -, rfl⟩ := hz'
  have hr : U.ι.base w ∈ Set.range U.ι.base := Set.mem_range_self w
  rw [eq_of_scheme_lem_249] at hr
  exact hr

private theorem eq_of_scheme_lem_196 {Y' : Scheme.{u}} (U : Y'.Opens) (D : Y'.Opens)
    (hD : D ≤ U) : U.ι ''ᵁ (U.ι ⁻¹ᵁ D) = D := by
  apply TopologicalSpace.Opens.ext
  rw [eq_of_scheme_lem_25, eq_of_scheme_lem_363, Set.image_preimage_eq_inter_range,
    eq_of_scheme_lem_249]
  exact Set.inter_eq_self_of_subset_left hD

private theorem of_scheme_lem_5 {X' Y' : Scheme.{u}} (f : X' ⟶ Y') {U : Y'.Opens}
    {V : X'.Opens} (h : V ≤ f ⁻¹ᵁ U) (r : Γ(Y', U)) :
    X'.basicOpen ((f.appLE U V h).hom r) = V ⊓ f ⁻¹ᵁ (Y'.basicOpen r) := by
  have h1 : (f.appLE U V h).hom r
      = (X'.presheaf.map (homOfLE h).op).hom ((f.app U).hom r) := rfl
  rw [h1, Scheme.basicOpen_res, Scheme.preimage_basicOpen]

private noncomputable def schemeDef_169 {Y' : Scheme.{u}} (U : Y'.Opens)
    (V : U.toScheme.Opens) : Γ(Y', U.ι ''ᵁ V) ≅ Γ(U.toScheme, V) := U.ι.appIso V

private theorem eq_of_scheme_lem_495 {Y' : Scheme.{u}} (U : Y'.Opens) (V : U.toScheme.Opens) :
    (schemeDef_169 U V).hom
      = U.ι.appLE (U.ι ''ᵁ V) V (U.ι.preimage_image_eq V).ge :=
  Scheme.Hom.appIso_hom' U.ι V

private theorem eq_of_scheme_lem_38 {X' Y' : Scheme.{u}} (f : X' ⟶ Y') {U₁ U₂ : Y'.Opens}
    (e : U₁ ≤ U₂) {V : X'.Opens} (h : V ≤ f ⁻¹ᵁ U₁) (h' : V ≤ f ⁻¹ᵁ U₂) :
    Y'.presheaf.map (homOfLE e).op ≫ f.appLE U₁ V h = f.appLE U₂ V h' :=
  Scheme.Hom.map_appLE f h (homOfLE e).op

theorem AuxNs5008.comap_of_sheaf_lem_4 {F : Y.IdealSheafData} (hF : AuxNs5008 F)
    (U : Y.Opens) : AuxNs5008 (F.comap U.ι) := by
  intro x
  obtain ⟨W, t, h_step_4077, ht, h_step_5656⟩ := hF (U.ι.base x)
  obtain ⟨V₀, h_step_13058, h_step_47763⟩ :=
    le_of_scheme_lem_35 U.toScheme x (U.ι ⁻¹ᵁ (W : Y.Opens)) h_step_4077
  have h_step_23758 : IsAffineOpen (U.ι ''ᵁ (V₀ : U.toScheme.Opens)) :=
    V₀.2.image_of_isOpenImmersion U.ι
  have h_step_10067 : U.ι.base x ∈ U.ι ''ᵁ (V₀ : U.toScheme.Opens) := ⟨x, h_step_13058, rfl⟩
  obtain ⟨a, b, hab, hya⟩ :=
    exists_basicOpen_le_affine_inter W.2 h_step_23758 (U.ι.base x) ⟨h_step_4077, h_step_10067⟩
  have h_step_7530 : Y.basicOpen a ≤ U.ι ''ᵁ (V₀ : U.toScheme.Opens) := by
    rw [hab]
    exact Y.basicOpen_le b
  have h_step_36136 : Y.basicOpen a ≤ U := h_step_7530.trans (le_of_scheme_lem_54 U (V₀ : U.toScheme.Opens))
  have h_step_5674 : Y.basicOpen a ≤ (W : Y.Opens) := Y.basicOpen_le a
  have h_step_13158 : U.ι ⁻¹ᵁ (Y.basicOpen a) ≤ (V₀ : U.toScheme.Opens) := by
    intro z hz
    have h2 : z ∈ U.ι ⁻¹ᵁ (U.ι ''ᵁ (V₀ : U.toScheme.Opens)) := h_step_7530 hz
    rwa [U.ι.preimage_image_eq] at h2
  have h_step_45921 : U.toScheme.basicOpen
      ((U.ι.appLE (W : Y.Opens) (V₀ : U.toScheme.Opens) h_step_47763).hom a)
      = U.ι ⁻¹ᵁ (Y.basicOpen a) := by
    rw [of_scheme_lem_5]
    exact inf_eq_right.mpr h_step_13158
  have h_step_1088 : IsAffineOpen (U.ι ⁻¹ᵁ (Y.basicOpen a)) := by
    rw [← h_step_45921]
    exact V₀.2.basicOpen _
  have h_step_5657 : U.ι ''ᵁ (U.ι ⁻¹ᵁ (Y.basicOpen a)) = Y.basicOpen a :=
    eq_of_scheme_lem_196 U (Y.basicOpen a) h_step_36136
  have h_step_10324 : (U.ι ''ᵁ (U.ι ⁻¹ᵁ (Y.basicOpen a))) ≤ (W : Y.Opens) := by
    rw [h_step_5657]
    exact h_step_5674
  have h_step_2393 : (U.ι ⁻¹ᵁ (Y.basicOpen a)) ≤ U.ι ⁻¹ᵁ (W : Y.Opens) := fun z hz => h_step_5674 hz
  refine ⟨⟨U.ι ⁻¹ᵁ (Y.basicOpen a), h_step_1088⟩,
    (U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) h_step_2393).hom t, hya, ?_, ?_⟩
  · have := W.2.isLocalization_basicOpen a
    have ht' : (Y.presheaf.map (homOfLE h_step_5674).op).hom t
        ∈ nonZeroDivisors Γ(Y, Y.basicOpen a) :=
      IsLocalization.nonZeroDivisors_le_comap (.powers a) Γ(Y, Y.basicOpen a) ht
    have h_step_30233 : Y.presheaf.map (homOfLE h_step_5674).op ≫ Y.presheaf.map (eqToHom h_step_5657).op ≫
        (schemeDef_169 U (U.ι ⁻¹ᵁ (Y.basicOpen a))).hom
        = U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) h_step_2393 := by
      rw [eq_of_scheme_lem_495, ← Category.assoc, ← Functor.map_comp]
      have h3 : eqToHom h_step_5657 ≫ homOfLE h_step_5674 = homOfLE h_step_10324 := Subsingleton.elim _ _
      have h_step_54981 : (homOfLE h_step_5674).op ≫ (eqToHom h_step_5657).op = (homOfLE h_step_10324).op := by
        rw [← op_comp, h3]
      rw [h_step_54981]
      exact eq_of_scheme_lem_38 U.ι h_step_10324 _ h_step_2393
    have hfin : (U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) h_step_2393).hom t
        = (schemeDef_169 U (U.ι ⁻¹ᵁ (Y.basicOpen a))).hom.hom
            ((Y.presheaf.map (eqToHom h_step_5657).op).hom
              ((Y.presheaf.map (homOfLE h_step_5674).op).hom t)) := by
      rw [← h_step_30233]
      rfl
    rw [hfin]
    exact aux_mem_lem_282
      (Y.presheaf.mapIso (eqToIso h_step_5657).op ≪≫ schemeDef_169 U (U.ι ⁻¹ᵁ (Y.basicOpen a))) ht'
  · rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 F U.ι W
      ⟨U.ι ⁻¹ᵁ (Y.basicOpen a), h_step_1088⟩ h_step_2393, h_step_5656, Ideal.map_span, Set.image_singleton]

theorem AuxNs5008.le_of_sheaf_comap_lem_4 {F : Y.IdealSheafData}
    (hF : AuxNs5008 F) (U : Y.Opens) {J J' : U.toScheme.IdealSheafData}
    (h : F.comap U.ι * J ≤ F.comap U.ι * J') : J ≤ J' :=
  (hF.comap_of_sheaf_lem_4 U).le_of_sheaf_lem_25 h

theorem AuxNs5008.eq_of_sheaf_comap_lem_5 {F : Y.IdealSheafData}
    (hF : AuxNs5008 F) (U : Y.Opens) {J J' : U.toScheme.IdealSheafData}
    (h : F.comap U.ι * J = F.comap U.ι * J') : J = J' :=
  (hF.comap_of_sheaf_lem_4 U).aux_eq_lem_5972 h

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

private theorem ideal_alg_hom_of_localization_lem {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] (I J : Ideal R) (aux_sym_5952 : J.FG) :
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
    obtain ⟨s, hs⟩ := aux_sym_5952
    obtain ⟨w, hab⟩ := IsLocalization.surj (M := Submonoid.powers r) b
    have key : ∀ g ∈ (s : Set R), ∃ n : ℕ, r ^ n * (w.1 * g) ∈ I := by
      intro g hg
      have h_step_31856 : g ∈ J := by
        rw [← hs]; exact Submodule.subset_span hg
      have h1 := Submodule.mem_colon.mp hb (algebraMap R S g) (Ideal.mem_map_of_mem _ h_step_31856)
      rw [smul_eq_mul] at h1
      have h2 : algebraMap R S (w.1 * g) ∈ Ideal.map (algebraMap R S) I := by
        have heq : algebraMap R S (w.1 * g) =
            b * algebraMap R S g * algebraMap R S (w.2 : R) := by
          rw [map_mul, ← hab]; ring
        rw [heq]
        exact Ideal.mul_mem_right _ _ h1
      exact mem_of_ideal_localization_lem_5 r I (w.1 * g) h2
    choose! n hn using key
    have h_step_55367 : r ^ (s.sup n) * w.1 ∈ I.colon J := by
      rw [← hs]
      refine submodule_mem_of_ideal_lem I (↑s) (r ^ (s.sup n) * w.1) ?_
      intro g hg
      have hle : n g ≤ s.sup n := Finset.le_sup (Finset.mem_coe.mp hg)
      have hg' := hn g hg
      have aux_sym_5406 : r ^ (s.sup n - n g) * r ^ (n g) = r ^ (s.sup n) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have aux_sym_8919 : r ^ (s.sup n) * w.1 * g = r ^ (s.sup n - n g) * (r ^ (n g) * (w.1 * g)) := by
        rw [← aux_sym_5406]; ring
      rw [aux_sym_8919]
      exact I.mul_mem_left _ hg'
    have hmem : r ^ (s.sup n) * (w.2 : R) ∈ Submonoid.powers r :=
      mul_mem (pow_mem (Submonoid.mem_powers r) _) w.2.2
    have hunit : IsUnit (algebraMap R S (r ^ (s.sup n) * (w.2 : R))) :=
      IsLocalization.map_units (M := Submonoid.powers r) S
        ⟨r ^ (s.sup n) * (w.2 : R), hmem⟩
    obtain ⟨v, aux_sym_6589⟩ := hunit.exists_right_inv
    have hb2 : b * algebraMap R S (r ^ (s.sup n) * (w.2 : R)) ∈
        Ideal.map (algebraMap R S) (I.colon J) := by
      have heq : b * algebraMap R S (r ^ (s.sup n) * (w.2 : R)) =
          algebraMap R S (r ^ (s.sup n) * w.1) := by
        rw [map_mul, map_mul, ← hab]; ring
      rw [heq]
      exact Ideal.mem_map_of_mem _ h_step_55367
    have hbv := Ideal.mul_mem_right v (Ideal.map (algebraMap R S) (I.colon J)) hb2
    rw [mul_assoc, aux_sym_6589, mul_one] at hbv
    exact hbv

theorem ideal_of_sheaf_lem_3 [IsLocallyNoetherian Y]
    (I' F : Y.IdealSheafData) (U : Y.affineOpens) (f : Γ(Y, U)) :
    Ideal.map (CommRingCat.Hom.hom (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op))
        ((I'.ideal U).colon (F.ideal U)) =
      (I'.ideal (Y.affineBasicOpen f)).colon (F.ideal (Y.affineBasicOpen f)) := by
  have := IsLocallyNoetherian.component_noetherian U
  have : IsLocalization.Away f Γ(Y, Y.basicOpen f) := U.2.isLocalization_basicOpen f
  have key := ideal_alg_hom_of_localization_lem (S := Γ(Y, Y.basicOpen f)) f (I'.ideal U) (F.ideal U)
    (IsNoetherian.noetherian (F.ideal U))
  rw [← I'.map_ideal_basicOpen U f, ← F.map_ideal_basicOpen U f]
  exact key

def sheafDef_17 [IsLocallyNoetherian Y] (I' F : Y.IdealSheafData) :
    Y.IdealSheafData where
  ideal U := (I'.ideal U).colon (F.ideal U)
  map_ideal_basicOpen := ideal_of_sheaf_lem_3 I' F

@[simp]
theorem eq_of_sheaf_lem_44 [IsLocallyNoetherian Y] (I' F : Y.IdealSheafData)
    (U : Y.affineOpens) :
    (sheafDef_17 I' F).ideal U = (I'.ideal U).colon (F.ideal U) :=
  rfl

private theorem eq_of_ideal_lem_21 {R : Type*} [CommRing R] {P J : Ideal R}
    (hP : ∃ f : R, P = Ideal.span {f}) (aux_sym_5952 : J ≤ P) : P * J.colon P = J := by
  obtain ⟨f, rfl⟩ := hP
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro a ha b hb
    have hb' := Submodule.mem_colon.mp hb a ha
    rw [smul_eq_mul] at hb'
    rw [mul_comm a b]
    exact hb'
  · intro y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (aux_sym_5952 hy)
    have hc : c ∈ J.colon (Ideal.span {f}) := by
      refine Submodule.mem_colon.2 ?_
      intro p hp
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      rw [smul_eq_mul]
      have aux_sym_8919 : c * (d * f) = d * (c * f) := by ring
      rw [aux_sym_8919]
      exact J.mul_mem_left d hy
    have hmem := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) hc
    rwa [mul_comm f c] at hmem

private theorem ideal_eq_of_scheme_sheaf_lem_7 {Y' : Scheme.{u}} (F : Y'.IdealSheafData)
    {W W' : Y'.affineOpens} (hW : W = W')
    (h : ∃ f : Γ(Y', W'), F.ideal W' = Ideal.span {f}) :
    ∃ f : Γ(Y', W), F.ideal W = Ideal.span {f} := by
  subst hW
  exact h

private theorem ideal_eq_of_scheme_sheaf_lem_2 {Y' : Scheme.{u}} (F : Y'.IdealSheafData)
    (hF : AuxNs5008 F) (U : Y'.affineOpens) (y : Y')
    (hy : y ∈ (U : Y'.Opens)) :
    ∃ g : Γ(Y', U), y ∈ Y'.basicOpen g ∧
      ∃ f : Γ(Y', Y'.affineBasicOpen g), F.ideal (Y'.affineBasicOpen g) = Ideal.span {f} := by
  obtain ⟨V, aux_sym_3082, hyV, h_step_6581, h_step_41594⟩ := hF y
  obtain ⟨g, h, heq, hyg⟩ := exists_basicOpen_le_affine_inter U.2 V.2 y ⟨hy, hyV⟩
  refine ⟨g, hyg, ?_⟩
  have h_step_22196 : Y'.affineBasicOpen g = Y'.affineBasicOpen h := Subtype.ext heq
  refine ideal_eq_of_scheme_sheaf_lem_7 F h_step_22196 ?_
  have aux_sym_5060 := F.map_ideal_basicOpen V h
  rw [h_step_41594, Ideal.map_span, Set.image_singleton] at aux_sym_5060
  exact ⟨_, aux_sym_5060.symm⟩

private theorem ideal_eq_of_scheme_lem_3 {Y' : Scheme.{u}} (U : Y'.affineOpens)
    (T : Set Γ(Y', U))
    (hcov : ∀ y : Y', y ∈ (U : Y'.Opens) → ∃ g ∈ T, y ∈ Y'.basicOpen g) :
    Ideal.span T = ⊤ := by
  refine ideal_eq_of_scheme_lem_2 U.2 T ?_
  intro y hy
  obtain ⟨g, h_step_3337, hyg⟩ := hcov y hy
  exact ⟨⟨g, h_step_3337⟩, hyg⟩

private theorem mem_of_scheme_sheaf_lem_12 {Y' : Scheme.{u}} [IsLocallyNoetherian Y']
    (F I' : Y'.IdealSheafData) (h_step_29674 : ∀ U : Y'.affineOpens, I'.ideal U ≤ F.ideal U)
    (U : Y'.affineOpens) (x : Γ(Y', U)) (hx : x ∈ I'.ideal U) (g : Γ(Y', U))
    (f : Γ(Y', Y'.affineBasicOpen g))
    (hf : F.ideal (Y'.affineBasicOpen g) = Ideal.span {f}) :
    ∃ n : ℕ, g ^ n * x ∈ F.ideal U * (I'.ideal U).colon (F.ideal U) := by
  have : IsLocalization.Away g Γ(Y', Y'.basicOpen g) := U.2.isLocalization_basicOpen g
  have h1 : Ideal.map (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op))
      (F.ideal U * (I'.ideal U).colon (F.ideal U)) = I'.ideal (Y'.affineBasicOpen g) := by
    rw [Ideal.map_mul, F.map_ideal_basicOpen U g,
      ideal_of_sheaf_lem_3 I' F U g]
    exact eq_of_ideal_lem_21 ⟨f, hf⟩ (h_step_29674 (Y'.affineBasicOpen g))
  have h2 : (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op)) x ∈
      Ideal.map (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op))
        (F.ideal U * (I'.ideal U).colon (F.ideal U)) := by
    rw [h1, ← I'.map_ideal_basicOpen U g]
    exact Ideal.mem_map_of_mem _ hx
  have h3 : algebraMap Γ(Y', U) Γ(Y', Y'.basicOpen g) x ∈
      Ideal.map (algebraMap Γ(Y', U) Γ(Y', Y'.basicOpen g))
        (F.ideal U * (I'.ideal U).colon (F.ideal U)) := h2
  exact mem_of_ideal_localization_lem_5 g _ x h3

theorem AuxNs5008.eq_of_sheaf_lem_22 [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : AuxNs5008 F) (hI : I' ≤ F) :
    F * sheafDef_17 I' F = I' := by
  have h_step_29674 : ∀ U : Y.affineOpens, I'.ideal U ≤ F.ideal U := fun U => hI U
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [eq_of_scheme_sheaf_lem_341, eq_of_sheaf_lem_44]
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro a ha b hb
    have hb' := Submodule.mem_colon.mp hb a ha
    rw [smul_eq_mul] at hb'
    rw [mul_comm a b]
    exact hb'
  · intro x hx
    have h_step_26873 : Ideal.span {g : Γ(Y, U) | ∃ f : Γ(Y, Y.affineBasicOpen g),
        F.ideal (Y.affineBasicOpen g) = Ideal.span {f}} = ⊤ := by
      refine ideal_eq_of_scheme_lem_3 U _ ?_
      intro y hy
      obtain ⟨g, hyg, hfg⟩ := ideal_eq_of_scheme_sheaf_lem_2 F hF U y hy
      exact ⟨g, hfg, hyg⟩
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ h_step_26873 x ?_
    intro r
    have hr : ∃ f : Γ(Y, Y.affineBasicOpen (r : Γ(Y, U))),
        F.ideal (Y.affineBasicOpen (r : Γ(Y, U))) = Ideal.span {f} := r.2
    obtain ⟨f, hf⟩ := hr
    obtain ⟨n, hn⟩ := mem_of_scheme_sheaf_lem_12 F I' h_step_29674 U x hx (r : Γ(Y, U)) f hf
    exact ⟨n, by rw [smul_eq_mul]; exact hn⟩

theorem AuxNs5008.aux_lem_20534 [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : AuxNs5008 F) (hI : I' ≤ F) :
    ∃ J : Y.IdealSheafData, F * J = I' :=
  ⟨sheafDef_17 I' F, hF.eq_of_sheaf_lem_22 hI⟩

theorem AuxNs5008.sheaf_eq_lem_3 [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : AuxNs5008 F) (hI : I' ≤ F) :
    ∃! J : Y.IdealSheafData, F * J = I' := by
  refine ⟨sheafDef_17 I' F, hF.eq_of_sheaf_lem_22 hI, ?_⟩
  intro J aux_sym_5952
  exact hF.aux_eq_lem_5972 (aux_sym_5952.trans (hF.eq_of_sheaf_lem_22 hI).symm)

variable {X X₁ : Scheme.{u}}

theorem comap_le_of_sheaf_lem_2 (π : X₁ ⟶ X) {Z I : X.IdealSheafData} {n : ℕ}
    (hI : I ≤ Z ^ n) : I.comap π ≤ schemeSheafComapDef_21 π Z ^ n := by
  rw [comap_eq_of_scheme_sheaf_lem_77, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]
  apply AlgebraicGeometry.Scheme.IdealSheafData.comap_mono
  exact hI

theorem sheaf_comap_eq_lem [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (aux_sym_5944 : AuxNs5008 (schemeSheafComapDef_21 π Z))
    (hI : I ≤ Z ^ n) :
    ∃! J : X₁.IdealSheafData, schemeSheafComapDef_21 π Z ^ n * J = I.comap π :=
  (aux_sym_5944.pow n).sheaf_eq_lem_3 (comap_le_of_sheaf_lem_2 π hI)

theorem sheaf_comap_eq_lem_2 [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : AuxNs5124 π Z) (hI : I ≤ Z ^ n) :
    ∃! J : X₁.IdealSheafData, schemeSheafComapDef_21 π Z ^ n * J = I.comap π := by
  have aux_sym_5944 : AuxNs5008 (schemeSheafComapDef_21 π Z) := by
    rw [comap_eq_of_scheme_sheaf_lem_77]
    exact hπ.1
  exact sheaf_comap_eq_lem π Z I n aux_sym_5944 hI

def sheafComapDef_6 [IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z I : X.IdealSheafData)
    (n : ℕ) (h_step_28436 : AuxNs5124 π Z) (_hI : I ≤ Z ^ n) : X₁.IdealSheafData :=
  sheafDef_17 (I.comap π) (schemeSheafComapDef_21 π Z ^ n)

theorem comap_eq_of_sheaf_lem_7 [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : AuxNs5124 π Z) (hI : I ≤ Z ^ n) :
    schemeSheafComapDef_21 π Z ^ n * sheafComapDef_6 π Z I n hπ hI = I.comap π := by
  have aux_sym_5944 : AuxNs5008 (schemeSheafComapDef_21 π Z) := by
    rw [comap_eq_of_scheme_sheaf_lem_77]
    exact hπ.1
  have hle : I.comap π ≤ schemeSheafComapDef_21 π Z ^ n := comap_le_of_sheaf_lem_2 π hI
  exact (aux_sym_5944.pow n).eq_of_sheaf_lem_22 hle

theorem eq_of_sheaf_comap_lem [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : AuxNs5124 π Z) (hI : I ≤ Z ^ n)
    (J : X₁.IdealSheafData) (aux_sym_5952 : schemeSheafComapDef_21 π Z ^ n * J = I.comap π) :
    J = sheafComapDef_6 π Z I n hπ hI :=
  (sheaf_comap_eq_lem_2 π Z I n hπ hI).unique aux_sym_5952
    (comap_eq_of_sheaf_lem_7 π Z I n hπ hI)

theorem of_sheaf_lem_41 [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (hπ : AuxNs5124 π Z) (hI : I ≤ Z) :
    schemeSheafComapDef_23 π Z I (sheafComapDef_6 π Z I 1 hπ (by simpa using hI)) := by
  have h := comap_eq_of_sheaf_lem_7 π Z I 1 hπ (by simpa using hI)
  rw [pow_one] at h
  exact h

theorem sheaf_exists_lem [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (hπ : AuxNs5124 π Z) (hI : I ≤ Z) :
    ∃! J : X₁.IdealSheafData, schemeSheafComapDef_23 π Z I J := by
  have hI1 : I ≤ Z ^ 1 := by
    rw [pow_one]
    exact hI
  have h := sheaf_comap_eq_lem_2 π Z I 1 hπ hI1
  rw [pow_one] at h
  exact h

end AuxNs6572

end
