import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.MatrixLinear.SchemesCurvesNs936Inj140
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffScheme
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyStruct218
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936PullbackSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeLe
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem ideal_eq_of_scheme_lem_118 {X : Scheme.{u}} (U : X.affineOpens) :
    (⊤ : X.IdealSheafData).ideal U = ⊤ := by simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_946 {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (e : (V : X.Opens) ≤ g ⁻¹ᵁ (U : Y.Opens)) (I J : Y.IdealSheafData) :
    ((I * J).comap g).ideal V = (I.comap g).ideal V * (J.comap g).ideal V := by
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (I * J) g U V e,
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I g U V e,
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 J g U V e,
    Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul]

private theorem scheme_le_lem_18 {Y : Scheme.{u}} (V : Y.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (Opens.map V.ι.base).obj V := by
  intro x _
  exact x.2

private theorem schemes_curves_eq_of_scheme_lem_296 {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (scheme_le_lem_18 V) = V.topIso.inv := by
  simp
  rfl

private theorem inj_surj_prop_of_scheme_lem {Y : Scheme.{u}} (V : Y.Opens) :
    Function.Injective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (scheme_le_lem_18 V))) ∧
      Function.Surjective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (scheme_le_lem_18 V))) := by
  rw [schemes_curves_eq_of_scheme_lem_296]
  exact V.topIso.commRingCatIsoToRingEquiv.symm.bijective

private theorem schemes_curves_eq_of_ideal_scheme_lem_964 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (htop : idealSchemeIdealDef_4 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have key := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (scheme_le_lem_18 V)
  rw [← schemes_curves_eq_of_ideal_scheme_lem_962, htop] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  have core_arithmetic_eq_of_matrix_lem_356 : Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (scheme_le_lem_18 V)))
      (D.ideal ⟨V, hV⟩) = ⊤ := key.symm
  have hbij := inj_surj_prop_of_scheme_lem V
  have hcomap : Ideal.comap (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (scheme_le_lem_18 V)))
      (Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (scheme_le_lem_18 V)))
        (D.ideal ⟨V, hV⟩)) = D.ideal ⟨V, hV⟩ := by
    apply Ideal.comap_map_of_bijective
    exact hbij
  rw [core_arithmetic_eq_of_matrix_lem_356, Ideal.comap_top] at hcomap
  exact hcomap.symm

private theorem schemes_curves_eq_of_scheme_lem_968 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p V m) (j : Fin m) :
    @schemesCurvesDef_648 k _ m Γ(X, V) _ c.algebra j = c.artinGaloisDef_50 j := by
  rw [mvpoly_poly_eq_lem_1606, c.mvpoly_poly_eq_lem_472, c.mvpoly_poly_eq_lem_468]

private theorem scheme_eq_lem_14 {X : Scheme.{u}} {V V' : X.Opens} (h : V' ≤ V) :
    Scheme.Hom.appTop (X.homOfLE h) ≫ V'.topIso.hom =
      V.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
  simp
  exact (X.presheaf.map_comp _ _).symm.trans
    ((AlgebraicGeometry.Scheme.schemes_curves_eq_of_scheme_lem_1036 _ _ _).trans (X.presheaf.map_comp _ _))

private theorem ideal_mem_of_scheme_lem_8 {X : Scheme.{u}} {V V' : X.Opens}
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hle : V' ≤ V) (x : ↥X)
    (hxV : x ∈ V) (h_mem_hyp_364 : x ∈ V') (s : Γ(X, V))
    (hs : s ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom s ∈ (hV'.primeIdealOf ⟨x, h_mem_hyp_364⟩).asIdeal := by
  have hres : X.presheaf.map (homOfLE hle).op ≫ X.presheaf.germ V' x h_mem_hyp_364
      = X.presheaf.germ V x hxV := X.presheaf.germ_res (homOfLE hle) x h_mem_hyp_364
  have h_step_hyp_46676 := congrArg
    (fun φ : Γ(X, V) ⟶ X.presheaf.stalk x => CommRingCat.Hom.hom φ s) hres
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h_step_hyp_46676
  have h1 : X.presheaf.germ V x hxV s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (ideal_iff_of_scheme_lem_4 hV x hxV s).mpr hs
  refine (ideal_iff_of_scheme_lem_4 hV' x h_mem_hyp_364 _).mp ?_
  show (X.presheaf.germ V' x h_mem_hyp_364).hom ((X.presheaf.map (homOfLE hle).op).hom s) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  rw [h_step_hyp_46676]
  exact h1

private theorem ideal_lt_of_scheme_lem {Y W : Scheme.{u}} {k : Type u}
    [Field k] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ W) (U : W.affineOpens) {V : Y.Opens}
    (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ (U : W.Opens)) {n : ℕ} (c : SchemesCurvesNs632 polynomial_rings_eq_lem_6492 V n) :
    ∀ (F : List W.IdealSheafData) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ h : i < F.length, γ i = none → idealSchemeIdealDef_4 ((F[i]'h).comap g) V = ⊤) →
      (∀ i, ∀ h : i < F.length, ∀ j, γ i = some j →
        idealSchemeIdealDef_4 ((F[i]'h).comap g) V = c.mvpolyPolyIdealDef_54 {j}) →
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i') →
      ∃ J : Finset (Fin n),
        (∀ j ∈ J, ∃ i, ∃ _ : i < F.length, γ i = some j) ∧
        (F.prod.comap g).ideal ⟨V, hV⟩ = Ideal.span {∏ j ∈ J, c.artinGaloisDef_50 j} := by
  intro F
  induction F with
  | nil =>
      intro γ _ _ _
      refine ⟨∅, by simp, ?_⟩
      have h1 : (([] : List W.IdealSheafData).prod).comap g = (⊤ : Y.IdealSheafData) := by
        rw [ideal_eq_of_scheme_lem_114]
        simp
      rw [h1, Finset.prod_empty, Ideal.span_singleton_one]
      exact ideal_eq_of_scheme_lem_118 _
  | cons D F ih =>
      intro γ hnone hsome hinj
      have hlen : ∀ i, i < F.length → i + 1 < (D :: F).length := by
        intro i hi
        simp only [List.length_cons]
        omega
      have hD0 : (0 : ℕ) < (D :: F).length := by
        simp only [List.length_cons]
        omega
      obtain ⟨J', h_step_hyp_8758, hJ'⟩ := ih (fun i => γ (i + 1))
        (fun i h hg => hnone (i + 1) (hlen i h) hg)
        (fun i h j hg => hsome (i + 1) (hlen i h) j hg)
        (fun i i' hi hi' j h1 h2 => by
          have h3 := hinj (i + 1) (i' + 1) (hlen i hi) (hlen i' hi') j h1 h2
          omega)
      have mvpoly_poly_tot_deg_le_lem_206 : ((D :: F).prod.comap g).ideal ⟨V, hV⟩
          = (D.comap g).ideal ⟨V, hV⟩ * ((F.prod).comap g).ideal ⟨V, hV⟩ := by
        rw [schemes_curves_eq_of_ideal_scheme_lem_100]
        exact schemes_curves_eq_of_ideal_scheme_lem_946 g U ⟨V, hV⟩ e D F.prod
      cases h_le_hyp_8336 : γ 0 with
      | none =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = ⊤ :=
            schemes_curves_eq_of_ideal_scheme_lem_964 _ hV (hnone 0 hD0 h_le_hyp_8336)
          refine ⟨J', ?_, ?_⟩
          · intro j hj
            obtain ⟨i, hi, h_eq_hyp_1808⟩ := h_step_hyp_8758 j hj
            exact ⟨i + 1, hlen i hi, h_eq_hyp_1808⟩
          · rw [mvpoly_poly_tot_deg_le_lem_206, hD, hJ', Ideal.top_mul]
      | some ideal_zmod_eventually_lem =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = Ideal.span {c.artinGaloisDef_50 ideal_zmod_eventually_lem} := by
            have h2 := SchemesCurvesNs632.ideal_eq_lem_158 c hV (D.comap g) {ideal_zmod_eventually_lem}
              (hsome 0 hD0 ideal_zmod_eventually_lem h_le_hyp_8336)
            rw [Finset.coe_singleton, Set.image_singleton] at h2
            exact h2
          have hj0 : ideal_zmod_eventually_lem ∉ J' := by
            intro h_step_hyp_38620
            obtain ⟨i, hi, h_eq_hyp_1808⟩ := h_step_hyp_8758 ideal_zmod_eventually_lem h_step_hyp_38620
            have h3 := hinj 0 (i + 1) hD0 (hlen i hi) ideal_zmod_eventually_lem h_le_hyp_8336 h_eq_hyp_1808
            omega
          refine ⟨insert ideal_zmod_eventually_lem J', ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact ⟨0, hD0, h_le_hyp_8336⟩
            · obtain ⟨i, hi, h_eq_hyp_1808⟩ := h_step_hyp_8758 j hj'
              exact ⟨i + 1, hlen i hi, h_eq_hyp_1808⟩
          · rw [mvpoly_poly_tot_deg_le_lem_206, hD, hJ', Ideal.span_singleton_mul_span_singleton,
              Finset.prod_insert hj0]

theorem schemes_curves_eq_lem_2910 : IdealClosedSuppStruct.{u} := by
  intro k _ W p _ E Z hE IsConvexMeasureExistsPred82 T h_step_hyp_30240 hcomp y
  have h_step_hyp_42972 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    schemes_curves_prop_of_ideal_lem_78 Z E IsConvexMeasureExistsPred82
  have h_step_hyp_51266 : AlgebraicGeometry.Smooth (T.ι ≫ (Z.subschemeι ≫ p)) := inferInstance
  obtain ⟨V, hV, hyV, n, c, γ, hγ, h_step_hyp_58760, hmem⟩ :=
    scheme_exists_of_ideal_closed_lem p E hE Z IsConvexMeasureExistsPred82 T h_step_hyp_30240 hcomp y
  obtain ⟨U, hyU, hU⟩ : ∃ U : W.Opens, (T.ι ≫ Z.subschemeι).base y ∈ U ∧ IsAffineOpen U := by
    obtain ⟨U, h_mem_hyp_2680, hxU, -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens W)
        (show (T.ι ≫ Z.subschemeι).base y ∈ (⊤ : W.Opens) from trivial)
    exact ⟨U, hxU, h_mem_hyp_2680⟩
  have h_mem_hyp_606 : y ∈ (V ⊓ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U : (T.toScheme).Opens) := ⟨hyV, hyU⟩
  obtain ⟨fs, h_val_hyp_300, hyf⟩ := hV.exists_basicOpen_le ⟨y, h_mem_hyp_606⟩ hyV
  obtain ⟨V', hV', h_le_hyp_8312, h_le_hyp_10690, h_mem_hyp_3384⟩ :
      ∃ V' : (T.toScheme).Opens, IsAffineOpen V' ∧ V' ≤ V ∧
        V' ≤ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U ∧ y ∈ V' :=
    ⟨T.toScheme.basicOpen fs, hV.basicOpen fs, le_trans h_val_hyp_300 inf_le_left,
      le_trans h_val_hyp_300 inf_le_right, hyf⟩
  have hγ' : ∀ i, ∀ h : i < E.length,
      (γ i = none → idealSchemeIdealDef_4 ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V' = ⊤) ∧
      (∀ j, γ i = some j →
        idealSchemeIdealDef_4 ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V'
          = (c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).mvpolyPolyIdealDef_54 {j}) := by
    intro i h
    refine ⟨fun hg => schemes_curves_eq_of_ideal_scheme_lem_806 _ h_le_hyp_8312 ((hγ i h).1 hg), fun j hg => ?_⟩
    exact schemes_curves_eq_of_ideal_lem_314 h_le_hyp_8312 c _ {j} ((hγ i h).2 j hg)
  obtain ⟨J₀, h_step_hyp_50648, hJ₀⟩ :=
    ideal_lt_of_scheme_lem (T.ι ≫ Z.subschemeι) ⟨U, hU⟩ hV' h_le_hyp_10690
      (c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312) E γ (fun i h => (hγ' i h).1) (fun i h => (hγ' i h).2) h_step_hyp_58760
  have h_mem_hyp_1432 : ∀ j ∈ J₀,
      (c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).artinGaloisDef_50 j ∈ (hV'.primeIdealOf ⟨y, h_mem_hyp_3384⟩).asIdeal := by
    intro j hj
    obtain ⟨i, hi, h_eq_hyp_1808⟩ := h_step_hyp_50648 j hj
    rw [SchemesCurvesNs936.SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_524 c h_le_hyp_8312 j]
    exact ideal_mem_of_scheme_lem_8 hV hV' h_le_hyp_8312 y hyV h_mem_hyp_3384 (c.artinGaloisDef_50 j) (hmem i hi j h_eq_hyp_1808)
  have h_step_hyp_7580 : Nontrivial ↥(T.toScheme.presheaf.obj (op V')) := by
    rcases subsingleton_or_nontrivial ↥(T.toScheme.presheaf.obj (op V')) with hs | hs
    · exfalso
      refine (hV'.primeIdealOf ⟨y, h_mem_hyp_3384⟩).isPrime.ne_top ?_
      rw [Ideal.eq_top_iff_one]
      have h_step_hyp_48100 : (1 : ↥(T.toScheme.presheaf.obj (op V'))) = 0 := @Subsingleton.elim _ hs 1 0
      rw [h_step_hyp_48100]
      exact Submodule.zero_mem _
    · exact hs
  have h_inj_hyp_346 : Function.Injective (c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).artinGaloisDef_50 := by
    have h := @inj_prop_lem_174 k _ n ↥(T.toScheme.presheaf.obj (op V')) _
      (c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).algebra ((c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).mvpoly_poly_prop_lem_136 hV') h_step_hyp_7580
    intro a b hab
    refine h ?_
    simp only [schemes_curves_eq_of_scheme_lem_968]
    exact hab
  have h_integral_hyp_2 := @ideal_prod_mem_lem_14 k _ n
    ↥(T.toScheme.presheaf.obj (op V')) _ (c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).algebra
    ((c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).mvpoly_poly_prop_lem_136 hV') J₀
  simp only [schemes_curves_eq_of_scheme_lem_968] at h_integral_hyp_2
  obtain ⟨N, f, h_step_hyp_44262, h_mem_hyp_2492⟩ :=
    schemes_curves_exists_of_ideal_lem_4 hV' (c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312) y h_mem_hyp_3384
      J₀ h_mem_hyp_1432
  choose ι hι using h_step_hyp_44262
  have h_inj_hyp_214 : ∀ a ∈ J₀.attach, ∀ b ∈ J₀.attach,
      (fun j : { x // x ∈ J₀ } => ι j.1 j.2) a = (fun j : { x // x ∈ J₀ } => ι j.1 j.2) b →
        a = b := by
    intro a _ b _ hab
    have h1 : (c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).artinGaloisDef_50 a.1 = (c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).artinGaloisDef_50 b.1 := by
      rw [← hι a.1 a.2, ← hι b.1 b.2]
      exact congrArg f hab
    exact Subtype.ext (h_inj_hyp_346 h1)
  have h_step_hyp_2348 : (∏ i ∈ J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), f i)
      = ∏ j ∈ J₀, (c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).artinGaloisDef_50 j := by
    rw [Finset.prod_image h_inj_hyp_214, ← Finset.prod_attach J₀ (fun j => (c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).artinGaloisDef_50 j)]
    exact Finset.prod_congr rfl fun j _ => hι j.1 j.2
  refine ⟨schemes_curves_prop_of_scheme_lem_370 (T.ι ≫ (Z.subschemeι ≫ p)) y,
    ⟨V', hV'⟩, h_mem_hyp_3384, N, f, J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), h_mem_hyp_2492, ?_⟩
  rw [Scheme.IdealSheafData.radical_ideal, hJ₀, h_integral_hyp_2.radical, h_step_hyp_2348]

end SchemesCurvesNs936

end
