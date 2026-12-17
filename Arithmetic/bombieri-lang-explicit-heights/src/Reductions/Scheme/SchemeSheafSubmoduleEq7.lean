import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.MvPolynomial.MvpolyFinrankSubmoduleInjective
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeMvpolyIdealIff
import Reductions.MvPolynomial.MvpolyIdealLocalRing
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdealEq2
import Reductions.Scheme.SchemeSheafMvpolyLe
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem sheaf_eq_of_scheme_lem_15 {X : Scheme.{u}} (U : X.affineOpens) :
    (⊤ : X.IdealSheafData).ideal U = ⊤ := by simp

private theorem comap_eq_of_scheme_sheaf_lem_192 {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (e : (V : X.Opens) ≤ g ⁻¹ᵁ (U : Y.Opens)) (I J : Y.IdealSheafData) :
    ((I * J).comap g).ideal V = (I.comap g).ideal V * (J.comap g).ideal V := by
  rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (I * J) g U V e,
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 I g U V e,
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 J g U V e,
    Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul]

private theorem le_of_scheme_lem_85 {Y : Scheme.{u}} (V : Y.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (Opens.map V.ι.base).obj V := by
  intro x _
  exact x.2

private theorem eq_of_scheme_lem_140 {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (le_of_scheme_lem_85 V) = V.topIso.inv := by
  simp
  rfl

private theorem injective_of_scheme_lem_5 {Y : Scheme.{u}} (V : Y.Opens) :
    Function.Injective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (le_of_scheme_lem_85 V))) ∧
      Function.Surjective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (le_of_scheme_lem_85 V))) := by
  rw [eq_of_scheme_lem_140]
  exact V.topIso.commRingCatIsoToRingEquiv.symm.bijective

private theorem eq_of_scheme_sheaf_lem_330 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (htop : schemeSheafComapDef_13 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have key := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (le_of_scheme_lem_85 V)
  rw [← comap_eq_of_scheme_sheaf_lem_196, htop] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  have aux_sym_4295 : Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (le_of_scheme_lem_85 V)))
      (D.ideal ⟨V, hV⟩) = ⊤ := key.symm
  have hbij := injective_of_scheme_lem_5 V
  have hcomap : Ideal.comap (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (le_of_scheme_lem_85 V)))
      (Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (le_of_scheme_lem_85 V)))
        (D.ideal ⟨V, hV⟩)) = D.ideal ⟨V, hV⟩ := by
    apply Ideal.comap_map_of_bijective
    exact hbij
  rw [aux_sym_4295, Ideal.comap_top] at hcomap
  exact hcomap.symm

private theorem eq_of_scheme_lem_437 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} {m : ℕ} (c : AuxNs4495 p V m) (j : Fin m) :
    @mvpolyAlgHomDef_22 k _ m Γ(X, V) _ c.algebra j = c.aux_sym_271 j := by
  rw [mvpoly_alg_hom_lem_15, c.mvpoly_alg_hom_eq_lem_12, c.mvpoly_eq_lem_43]

private theorem scheme_lem_3 {X : Scheme.{u}} {V V' : X.Opens} (h : V' ≤ V) :
    Scheme.Hom.appTop (X.homOfLE h) ≫ V'.topIso.hom =
      V.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
  simp
  exact (X.presheaf.map_comp _ _).symm.trans
    ((AlgebraicGeometry.Scheme.eq_of_scheme_lem_463 _ _ _).trans (X.presheaf.map_comp _ _))

private theorem mem_of_scheme_lem_20 {X : Scheme.{u}} {V V' : X.Opens}
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hle : V' ≤ V) (x : ↥X)
    (hxV : x ∈ V) (h_step_4201 : x ∈ V') (s : Γ(X, V))
    (hs : s ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom s ∈ (hV'.primeIdealOf ⟨x, h_step_4201⟩).asIdeal := by
  have hres : X.presheaf.map (homOfLE hle).op ≫ X.presheaf.germ V' x h_step_4201
      = X.presheaf.germ V x hxV := X.presheaf.germ_res (homOfLE hle) x h_step_4201
  have h_step_41252 := congrArg
    (fun φ : Γ(X, V) ⟶ X.presheaf.stalk x => CommRingCat.Hom.hom φ s) hres
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h_step_41252
  have h1 : X.presheaf.germ V x hxV s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (local_ring_iff_of_scheme_lem hV x hxV s).mpr hs
  refine (local_ring_iff_of_scheme_lem hV' x h_step_4201 _).mp ?_
  show (X.presheaf.germ V' x h_step_4201).hom ((X.presheaf.map (homOfLE hle).op).hom s) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  rw [h_step_41252]
  exact h1

private theorem sheaf_ideal_lt_of_scheme_lem {Y W : Scheme.{u}} {k : Type u}
    [Field k] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ W) (U : W.affineOpens) {V : Y.Opens}
    (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ (U : W.Opens)) {n : ℕ} (c : AuxNs4495 aux_sym_9633 V n) :
    ∀ (F : List W.IdealSheafData) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ h : i < F.length, γ i = none → schemeSheafComapDef_13 ((F[i]'h).comap g) V = ⊤) →
      (∀ i, ∀ h : i < F.length, ∀ j, γ i = some j →
        schemeSheafComapDef_13 ((F[i]'h).comap g) V = c.finsetDef_119 {j}) →
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i') →
      ∃ J : Finset (Fin n),
        (∀ j ∈ J, ∃ i, ∃ _ : i < F.length, γ i = some j) ∧
        (F.prod.comap g).ideal ⟨V, hV⟩ = Ideal.span {∏ j ∈ J, c.aux_sym_271 j} := by
  intro F
  induction F with
  | nil =>
      intro γ _ _ _
      refine ⟨∅, by simp, ?_⟩
      have h1 : (([] : List W.IdealSheafData).prod).comap g = (⊤ : Y.IdealSheafData) := by
        rw [sheaf_list_eq_of_scheme_lem_13]
        simp
      rw [h1, Finset.prod_empty, Ideal.span_singleton_one]
      exact sheaf_eq_of_scheme_lem_15 _
  | cons D F ih =>
      intro γ hnone hsome hinj
      have hlen : ∀ i, i < F.length → i + 1 < (D :: F).length := by
        intro i hi
        simp only [List.length_cons]
        omega
      have hD0 : (0 : ℕ) < (D :: F).length := by
        simp only [List.length_cons]
        omega
      obtain ⟨J', h_step_7701, hJ'⟩ := ih (fun i => γ (i + 1))
        (fun i h hg => hnone (i + 1) (hlen i h) hg)
        (fun i h j hg => hsome (i + 1) (hlen i h) j hg)
        (fun i i' hi hi' j h1 h2 => by
          have h3 := hinj (i + 1) (i' + 1) (hlen i hi) (hlen i' hi') j h1 h2
          omega)
      have aux_sym_8200 : ((D :: F).prod.comap g).ideal ⟨V, hV⟩
          = (D.comap g).ideal ⟨V, hV⟩ * ((F.prod).comap g).ideal ⟨V, hV⟩ := by
        rw [prod_eq_of_scheme_sheaf_lem]
        exact comap_eq_of_scheme_sheaf_lem_192 g U ⟨V, hV⟩ e D F.prod
      cases h_step_29846 : γ 0 with
      | none =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = ⊤ :=
            eq_of_scheme_sheaf_lem_330 _ hV (hnone 0 hD0 h_step_29846)
          refine ⟨J', ?_, ?_⟩
          · intro j hj
            obtain ⟨i, hi, h_step_10321⟩ := h_step_7701 j hj
            exact ⟨i + 1, hlen i hi, h_step_10321⟩
          · rw [aux_sym_8200, hD, hJ', Ideal.top_mul]
      | some aux_sym_3336 =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = Ideal.span {c.aux_sym_271 aux_sym_3336} := by
            have h2 := AuxNs4495.ideal_eq_of_sheaf_finset_lem c hV (D.comap g) {aux_sym_3336}
              (hsome 0 hD0 aux_sym_3336 h_step_29846)
            rw [Finset.coe_singleton, Set.image_singleton] at h2
            exact h2
          have hj0 : aux_sym_3336 ∉ J' := by
            intro h_step_34099
            obtain ⟨i, hi, h_step_10321⟩ := h_step_7701 aux_sym_3336 h_step_34099
            have h3 := hinj 0 (i + 1) hD0 (hlen i hi) aux_sym_3336 h_step_29846 h_step_10321
            omega
          refine ⟨insert aux_sym_3336 J', ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact ⟨0, hD0, h_step_29846⟩
            · obtain ⟨i, hi, h_step_10321⟩ := h_step_7701 j hj'
              exact ⟨i + 1, hlen i hi, h_step_10321⟩
          · rw [aux_sym_8200, hD, hJ', Ideal.span_singleton_mul_span_singleton,
              Finset.prod_insert hj0]

theorem aux_lem_23847 : schemeSheafListDef_9.{u} := by
  intro k _ W p _ E Z hE aux_sym_5944 T h_step_26687 hcomp y
  have h_step_37961 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    of_sheaf_list_lem_17 Z E aux_sym_5944
  have h_step_45398 : AlgebraicGeometry.Smooth (T.ι ≫ (Z.subschemeι ≫ p)) := inferInstance
  obtain ⟨V, hV, hyV, n, c, γ, hγ, h_step_52011, hmem⟩ :=
    option_comap_lt_of_scheme_lem_3 p E hE Z aux_sym_5944 T h_step_26687 hcomp y
  obtain ⟨U, hyU, hU⟩ : ∃ U : W.Opens, (T.ι ≫ Z.subschemeι).base y ∈ U ∧ IsAffineOpen U := by
    obtain ⟨U, h_step_34530, hxU, -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens W)
        (show (T.ι ≫ Z.subschemeι).base y ∈ (⊤ : W.Opens) from trivial)
    exact ⟨U, hxU, h_step_34530⟩
  have h_step_7487 : y ∈ (V ⊓ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U : (T.toScheme).Opens) := ⟨hyV, hyU⟩
  obtain ⟨fs, h_step_48416, hyf⟩ := hV.exists_basicOpen_le ⟨y, h_step_7487⟩ hyV
  obtain ⟨V', hV', h_step_29783, h_step_38181, h_step_44112⟩ :
      ∃ V' : (T.toScheme).Opens, IsAffineOpen V' ∧ V' ≤ V ∧
        V' ≤ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U ∧ y ∈ V' :=
    ⟨T.toScheme.basicOpen fs, hV.basicOpen fs, le_trans h_step_48416 inf_le_left,
      le_trans h_step_48416 inf_le_right, hyf⟩
  have hγ' : ∀ i, ∀ h : i < E.length,
      (γ i = none → schemeSheafComapDef_13 ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V' = ⊤) ∧
      (∀ j, γ i = some j →
        schemeSheafComapDef_13 ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V'
          = (c.aux_decl_105 h_step_29783).finsetDef_119 {j}) := by
    intro i h
    refine ⟨fun hg => eq_of_scheme_sheaf_lem_278 _ h_step_29783 ((hγ i h).1 hg), fun j hg => ?_⟩
    exact eq_of_sheaf_finset_lem_3 h_step_29783 c _ {j} ((hγ i h).2 j hg)
  obtain ⟨J₀, h_step_44851, hJ₀⟩ :=
    sheaf_ideal_lt_of_scheme_lem (T.ι ≫ Z.subschemeι) ⟨U, hU⟩ hV' h_step_38181
      (c.aux_decl_105 h_step_29783) E γ (fun i h => (hγ' i h).1) (fun i h => (hγ' i h).2) h_step_52011
  have h_step_17602 : ∀ j ∈ J₀,
      (c.aux_decl_105 h_step_29783).aux_sym_271 j ∈ (hV'.primeIdealOf ⟨y, h_step_44112⟩).asIdeal := by
    intro j hj
    obtain ⟨i, hi, h_step_10321⟩ := h_step_44851 j hj
    rw [AuxNs6572.AuxNs4495.eq_of_scheme_lem_239 c h_step_29783 j]
    exact mem_of_scheme_lem_20 hV hV' h_step_29783 y hyV h_step_44112 (c.aux_sym_271 j) (hmem i hi j h_step_10321)
  have h_step_6645 : Nontrivial ↥(T.toScheme.presheaf.obj (op V')) := by
    rcases subsingleton_or_nontrivial ↥(T.toScheme.presheaf.obj (op V')) with hs | hs
    · exfalso
      refine (hV'.primeIdealOf ⟨y, h_step_44112⟩).isPrime.ne_top ?_
      rw [Ideal.eq_top_iff_one]
      have h_step_42554 : (1 : ↥(T.toScheme.presheaf.obj (op V'))) = 0 := @Subsingleton.elim _ hs 1 0
      rw [h_step_42554]
      exact Submodule.zero_mem _
    · exact hs
  have h_step_55393 : Function.Injective (c.aux_decl_105 h_step_29783).aux_sym_271 := by
    have h := @aux_injective_lem_265 k _ n ↥(T.toScheme.presheaf.obj (op V')) _
      (c.aux_decl_105 h_step_29783).algebra ((c.aux_decl_105 h_step_29783).mvpoly_lem_101 hV') h_step_6645
    intro a b hab
    refine h ?_
    simp only [eq_of_scheme_lem_437]
    exact hab
  have h_step_3470 := @ideal_prod_mem_of_finset_lem_3 k _ n
    ↥(T.toScheme.presheaf.obj (op V')) _ (c.aux_decl_105 h_step_29783).algebra
    ((c.aux_decl_105 h_step_29783).mvpoly_lem_101 hV') J₀
  simp only [eq_of_scheme_lem_437] at h_step_3470
  obtain ⟨N, f, h_step_39107, h_step_32159⟩ :=
    eq_of_finset_lem_50 hV' (c.aux_decl_105 h_step_29783) y h_step_44112
      J₀ h_step_17602
  choose ι hι using h_step_39107
  have h_step_36169 : ∀ a ∈ J₀.attach, ∀ b ∈ J₀.attach,
      (fun j : { x // x ∈ J₀ } => ι j.1 j.2) a = (fun j : { x // x ∈ J₀ } => ι j.1 j.2) b →
        a = b := by
    intro a _ b _ hab
    have h1 : (c.aux_decl_105 h_step_29783).aux_sym_271 a.1 = (c.aux_decl_105 h_step_29783).aux_sym_271 b.1 := by
      rw [← hι a.1 a.2, ← hι b.1 b.2]
      exact congrArg f hab
    exact Subtype.ext (h_step_55393 h1)
  have h_step_2011 : (∏ i ∈ J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), f i)
      = ∏ j ∈ J₀, (c.aux_decl_105 h_step_29783).aux_sym_271 j := by
    rw [Finset.prod_image h_step_36169, ← Finset.prod_attach J₀ (fun j => (c.aux_decl_105 h_step_29783).aux_sym_271 j)]
    exact Finset.prod_congr rfl fun j _ => hι j.1 j.2
  refine ⟨of_scheme_lem_216 (T.ι ≫ (Z.subschemeι ≫ p)) y,
    ⟨V', hV'⟩, h_step_44112, N, f, J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), h_step_32159, ?_⟩
  rw [Scheme.IdealSheafData.radical_ideal, hJ₀, h_step_3470.radical, h_step_2011]

end AuxNs6572

end
