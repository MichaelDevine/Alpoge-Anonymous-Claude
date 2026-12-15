import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart30
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936PullbackSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936DetEq138
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936GeometrySchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

section Compare

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

private theorem schemes_curves_eq_of_scheme_lem_562 (X : Scheme.{u}) {A B : (X.Opens)ᵒᵖ} (g₁ g₂ : A ⟶ B) :
    X.presheaf.map g₁ = X.presheaf.map g₂ :=
  congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

private theorem schemes_curves_eq_of_scheme_lem_1144 {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    (w : Γ(U.toScheme, ⊤)) :
    V.topIso.hom.hom ((X.homOfLE h).appTop.hom w)
      = (X.presheaf.map (homOfLE h).op).hom (U.topIso.hom.hom w) := by
  have key : (X.homOfLE h).appTop ≫ V.topIso.hom
      = U.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
    simp
    exact Eq.trans (X.presheaf.map_comp _ _).symm
      (Eq.trans (schemes_curves_eq_of_scheme_lem_562 X _ _) (X.presheaf.map_comp _ _))
  have h2 := congrArg (fun f : Γ(U.toScheme, ⊤) ⟶ Γ(X, V) => CommRingCat.Hom.hom f w) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

private theorem schemes_curves_mem_of_ideal_scheme_lem_66 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    {y : Γ(X, U)} (hy : y ∈ D.ideal ⟨U, hU⟩) :
    (X.presheaf.map (homOfLE h).op).hom y ∈ D.ideal ⟨V, hV⟩ := by
  have hcomap : D.ideal ⟨U, hU⟩
      ≤ (D.ideal ⟨V, hV⟩).comap (X.presheaf.map (homOfLE h).op).hom :=
    D.ideal_le_comap_ideal h
  exact hcomap hy

private theorem schemes_curves_le_of_ideal_scheme_lem_68 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D E : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (hDE : D.ideal ⟨U, hU⟩ ≤ E.ideal ⟨U, hU⟩) : D.ideal ⟨V, hV⟩ ≤ E.ideal ⟨V, hV⟩ := by
  let _ : Algebra k Γ(X, U) := schemesCurvesDef_540 k p U
  have : IsNoetherianRing Γ(X, U) :=
    schemes_curves_prop_lem_690 k p ⟨U, hU⟩ (schemes_curves_eq_of_scheme_lem_832 k p U)
  obtain ⟨s, hs⟩ : (D.ideal ⟨U, hU⟩).FG := IsNoetherian.noetherian _
  have hs' : Ideal.span (↑s : Set Γ(X, U)) = D.ideal ⟨U, hU⟩ := hs
  have h_mem_hyp_2074 : D.ideal ⟨V, hV⟩
      = Ideal.span ((X.presheaf.map (homOfLE h).op).hom '' (↑s : Set Γ(X, U))) :=
    ideal_eq_of_scheme_lem_54 D hU hV h (↑s : Set Γ(X, U)) hs'.symm
  rw [h_mem_hyp_2074, Ideal.span_le]
  rintro _ ⟨y, hy, rfl⟩
  have h_mem_hyp_2138 : y ∈ D.ideal ⟨U, hU⟩ := by
    rw [← hs']
    exact Ideal.subset_span hy
  exact schemes_curves_mem_of_ideal_scheme_lem_66 k p E hU hV h (hDE h_mem_hyp_2138)

private theorem schemes_curves_eq_of_ideal_scheme_lem_686 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c c' : SchemesCurvesNs632 p V n) (j : Fin n) (h_step_hyp_46074 : c'.artinGaloisDef_50 j = c.artinGaloisDef_50 j)
    (D : X.IdealSheafData) (hD : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 {j}) :
    idealSchemeIdealDef_4 D V = c'.mvpolyPolyIdealDef_54 {j} := by
  have h1 : D.ideal ⟨V, hV⟩
      = Ideal.span (c.artinGaloisDef_50 '' ((({j} : Finset (Fin n))) : Set (Fin n))) :=
    c.ideal_eq_lem_158 hV D {j} hD
  refine schemes_curves_eq_of_ideal_scheme_lem_210 hV c' D {j} ?_
  rw [h1, Finset.coe_singleton, Set.image_singleton, Set.image_singleton, h_step_hyp_46074]

theorem schemes_curves_exists_of_ideal_lem_12 (A : X.IdealSheafData) {μ : ℕ}
    (hμ : 1 ≤ μ) (N : List X.IdealSheafData) (H₁ H₂ : X.IdealSheafData)
    (h_step_hyp_45366 : SchemesCurvesNs108 p (H₁ :: N)) (h_step_hyp_32774 : SchemesCurvesNs108 p (H₂ :: N))
    (hadm₁ : SchemesCurvesNs646 k p A μ H₁)
    (hadm₂ : SchemesCurvesNs646 k p A μ H₂)
    (x : X) (hx : x ∈ IsIdealAbsIdealIffPred2 A μ) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hxV : x ∈ V) (n : ℕ) (c₁ : SchemesCurvesNs632 p V n)
      (c₂ : SchemesCurvesNs632 p V n) (γ : ℕ → Option (Fin n)) (j₀ : Fin n),
      idealSchemeIdealDef_4 H₁ V = c₁.mvpolyPolyIdealDef_54 {j₀} ∧
      idealSchemeIdealDef_4 H₂ V = c₂.mvpolyPolyIdealDef_54 {j₀} ∧
      IsIdealSchemePropPred16 k p A μ c₁ j₀ ∧
      IsIdealSchemePropPred16 k p A μ c₂ j₀ ∧
      (X.presheaf.germ V x hxV).hom (c₁.artinGaloisDef_50 j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (X.presheaf.germ V x hxV).hom (c₂.artinGaloisDef_50 j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (∀ j : Fin n, j ≠ j₀ → c₂.artinGaloisDef_50 j = c₁.artinGaloisDef_50 j) ∧
      (∀ i : ℕ, ∀ hi : i < N.length,
        (γ i = none → idealSchemeIdealDef_4 (N[i]'hi) V = ⊤) ∧
          ∀ j : Fin n, γ i = some j → idealSchemeIdealDef_4 (N[i]'hi) V = c₁.mvpolyPolyIdealDef_54 {j}) ∧
      (∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
        γ i = some j → γ i' = some j → i = i') ∧
      (∀ i : ℕ, γ i ≠ some j₀) := by
  classical
  have h_supp_mem_hyp_10 : x ∈ H₁.support := hadm₁.supp_subset_of_ideal_lem hμ hx
  have h_supp_mem_hyp_52 : x ∈ H₂.support := hadm₂.supp_subset_of_ideal_lem hμ hx
  obtain ⟨U₁, hU₁, h_step_hyp_15262, h_step_hyp_20570⟩ := (disjoint_exists_of_ideal_lem k p A μ H₁).mp hadm₁ x
  obtain ⟨n₁, d₁, i₁, h_step_hyp_41800, h_step_hyp_9532⟩ :
      ∃ (n : ℕ) (c : SchemesCurvesNs632 p U₁ n) (j : Fin n),
        idealSchemeIdealDef_4 H₁ U₁ = c.mvpolyPolyIdealDef_54 {j} ∧ IsIdealSchemePropPred16 k p A μ c j := by
    rcases h_step_hyp_20570 with ⟨hdisj, -⟩ | hc
    · exact absurd h_step_hyp_15262 (Set.disjoint_left.mp hdisj hx)
    · exact hc
  obtain ⟨U₂, hU₂, h_step_hyp_19046, h_step_hyp_60732⟩ := (disjoint_exists_of_ideal_lem k p A μ H₂).mp hadm₂ x
  obtain ⟨n₂, d₂, i₂, h_step_hyp_62664, h_step_hyp_51312⟩ :
      ∃ (n : ℕ) (c : SchemesCurvesNs632 p U₂ n) (j : Fin n),
        idealSchemeIdealDef_4 H₂ U₂ = c.mvpolyPolyIdealDef_54 {j} ∧ IsIdealSchemePropPred16 k p A μ c j := by
    rcases h_step_hyp_60732 with ⟨hdisj, -⟩ | hc
    · exact absurd h_step_hyp_19046 (Set.disjoint_left.mp hdisj hx)
    · exact hc
  have hM₁ : H₁.ideal ⟨U₁, hU₁⟩ ≤ (idealIdealDef_2 k p A μ).ideal ⟨U₁, hU₁⟩ := by
    have h1 : H₁.ideal ⟨U₁, hU₁⟩
        = Ideal.span (d₁.artinGaloisDef_50 '' ((({i₁} : Finset (Fin n₁))) : Set (Fin n₁))) :=
      d₁.ideal_eq_lem_158 hU₁ H₁ {i₁} h_step_hyp_41800
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (schemes_curves_iff_of_ideal_lem_32 k p A μ hU₁ d₁ i₁).mp h_step_hyp_9532
  have hM₂ : H₂.ideal ⟨U₂, hU₂⟩ ≤ (idealIdealDef_2 k p A μ).ideal ⟨U₂, hU₂⟩ := by
    have h1 : H₂.ideal ⟨U₂, hU₂⟩
        = Ideal.span (d₂.artinGaloisDef_50 '' ((({i₂} : Finset (Fin n₂))) : Set (Fin n₂))) :=
      d₂.ideal_eq_lem_158 hU₂ H₂ {i₂} h_step_hyp_62664
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (schemes_curves_iff_of_ideal_lem_32 k p A μ hU₂ d₂ i₂).mp h_step_hyp_51312
  have h_eq_hyp_3932 := (schemes_curves_prop_of_ideal_scheme_lem_582 p (H₁ :: N)).mp h_step_hyp_45366
  have h_eq_hyp_28 := (schemes_curves_prop_of_ideal_scheme_lem_582 p (H₂ :: N)).mp h_step_hyp_32774
  have h_step_hyp_43878 : SchemesCurvesNs714 H₂ :=
    ((schemes_curves_iff_of_ideal_scheme_lem_28 p H₂).mp (h_eq_hyp_28.1 H₂ (by simp))).1
  obtain ⟨⟨W₂, hW₂⟩, f₂, h_step_hyp_6924, -, h_step_hyp_19290⟩ := h_step_hyp_43878 x
  obtain ⟨W, hxW, m₀, c₀, a, hainj, h_step_hyp_14020, h_step_hyp_12040⟩ := (h_eq_hyp_3932.2 x).convex_measure_exists_lem_112
  obtain ⟨V₀, h_step_hyp_56514, h_step_hyp_14810, h_step_hyp_37326⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxW
  have h_step_hyp_53970 : IsAffineOpen V₀ := h_step_hyp_56514
  have h_step_hyp_38056 : ∀ i : ℕ, ∀ hi : i < (H₁ :: N).length,
      (a i = none → idealSchemeIdealDef_4 ((H₁ :: N)[i]'hi) V₀ = ⊤) ∧
        ∀ j : Fin m₀, a i = some j →
          idealSchemeIdealDef_4 ((H₁ :: N)[i]'hi) V₀ = (c₀.core_arithmetic_prop_of_inj_lem h_step_hyp_37326).mvpolyPolyIdealDef_54 {j} := by
    intro i hi
    refine ⟨fun hn => schemes_curves_eq_of_ideal_scheme_lem_806 _ h_step_hyp_37326 (h_step_hyp_14020 i hi hn), ?_⟩
    intro j hj
    exact schemes_curves_eq_of_ideal_lem_314 h_step_hyp_37326 c₀ _ {j} (h_step_hyp_12040 i hi j hj)
  have h_inj_hyp_24 : ∀ i i' : ℕ, i < (H₁ :: N).length → i' < (H₁ :: N).length →
      ∀ j : Fin m₀, a i = some j → a i' = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    exact hainj i hi i' hi' j h1 h2
  obtain ⟨U', hU', h_eq_hyp_1782, n', c', a', h_step_hyp_20890, h_inj_hyp_128, h_step_hyp_61838⟩ :=
    schemes_curves_exists_of_ideal_lem_32 (H₁ :: N) x V₀ h_step_hyp_53970 h_step_hyp_14810 (c₀.core_arithmetic_prop_of_inj_lem h_step_hyp_37326) a h_step_hyp_38056 h_inj_hyp_24
  have h_eq_hyp_2556 : 0 < (H₁ :: N).length := by simp
  obtain ⟨j₀, prop_fld_236⟩ : ∃ t : Fin n', a' 0 = some t := by
    cases h0 : a' 0 with
    | none =>
      exfalso
      have htop := (h_step_hyp_20890 0 h_eq_hyp_2556).1 h0
      simp only [List.getElem_cons_zero] at htop
      exact supp_prop_of_ideal_scheme_lem_2 H₁ U' htop x h_eq_hyp_1782 h_supp_mem_hyp_10
    | some t => exact ⟨t, rfl⟩
  have h_step_hyp_60224 : idealSchemeIdealDef_4 H₁ U' = c'.mvpolyPolyIdealDef_54 {j₀} := by
    have h1 := (h_step_hyp_20890 0 h_eq_hyp_2556).2 j₀ prop_fld_236
    simpa only [List.getElem_cons_zero] using h1
  obtain ⟨γ, h_step_hyp_57190, h_step_hyp_45972⟩ :
      ∃ γ : ℕ → Option (Fin n'),
        (∀ i : ℕ, i < N.length → γ i = a' (i + 1)) ∧
        (∀ i : ℕ, ¬ i < N.length → γ i = none) :=
    ⟨fun i => if i < N.length then a' (i + 1) else none, fun i hi => if_pos hi,
      fun i hi => if_neg hi⟩
  have h_inj_hyp_192 : IsIdealSuppSchemeExistsPred γ N.length := by
    intro i i' hi hi' j hj hj'
    rw [h_step_hyp_57190 i hi] at hj
    rw [h_step_hyp_57190 i' hi'] at hj'
    have h1 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h2 : i' + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h3 := h_inj_hyp_128 (i + 1) (i' + 1) h1 h2 j hj hj'
    omega
  have h_step_hyp_30856 : ∀ i : ℕ, γ i ≠ some j₀ := by
    intro i hcon
    by_cases hi : i < N.length
    · rw [h_step_hyp_57190 i hi] at hcon
      have h1 : i + 1 < (H₁ :: N).length := by
        simp only [List.length_cons]
        omega
      have h3 := h_inj_hyp_128 (i + 1) 0 h1 h_eq_hyp_2556 j₀ hcon prop_fld_236
      omega
    · rw [h_step_hyp_45972 i hi] at hcon
      exact Option.some_ne_none j₀ hcon.symm
  have h_step_hyp_7488 : IsIdealSchemePropPred18 c' γ N := by
    intro i hi
    have h_lt_hyp_1496 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h_eq_hyp_5016 : (H₁ :: N)[i + 1]'h_lt_hyp_1496 = N[i]'hi := by simp
    refine ⟨?_, ?_⟩
    · intro hnone
      have ha' : a' (i + 1) = none := by
        rw [← h_step_hyp_57190 i hi]
        exact hnone
      have htop := (h_step_hyp_20890 (i + 1) h_lt_hyp_1496).1 ha'
      rw [h_eq_hyp_5016] at htop
      exact htop
    · intro j hj
      have ha' : a' (i + 1) = some j := by
        rw [← h_step_hyp_57190 i hi]
        exact hj
      have h2 := (h_step_hyp_20890 (i + 1) h_lt_hyp_1496).2 j ha'
      rw [h_eq_hyp_5016] at h2
      exact h2
  have h_step_hyp_16150 : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n',
      γ i = some j → x ∈ (N[i]'hi).support := by
    intro i hi j hj
    have h_lt_hyp_1496 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have ha' : a' (i + 1) = some j := by
      rw [← h_step_hyp_57190 i hi]
      exact hj
    have h2 := (h_step_hyp_7488 i hi).2 j hj
    have h_ideal_norm_ideal_le_hyp_10 : (N[i]'hi).ideal ⟨U', hU'⟩ = Ideal.span {c'.artinGaloisDef_50 j} := by
      have h3 := c'.ideal_eq_lem_158 hU' (N[i]'hi) {j} h2
      rwa [Finset.coe_singleton, Set.image_singleton] at h3
    refine supp_mem_of_ideal_scheme_lem_2 (N[i]'hi) hU' h_eq_hyp_1782 ?_
    rw [h_ideal_norm_ideal_le_hyp_10, Ideal.span_le, Set.singleton_subset_iff]
    exact h_step_hyp_61838 (i + 1) h_lt_hyp_1496 j ha'
  obtain ⟨V, h_step_hyp_15584, hxV, h_subset_hyp_188⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ U' ⊓ U₁ ⊓ U₂ ⊓ W₂ from ⟨⟨⟨h_eq_hyp_1782, h_step_hyp_15262⟩, h_step_hyp_19046⟩, h_step_hyp_6924⟩)
  have hV : IsAffineOpen V := h_step_hyp_15584
  have hVU' : V ≤ U' := le_trans h_subset_hyp_188 (le_trans inf_le_left (le_trans inf_le_left inf_le_left))
  have h_le_hyp_1590 : V ≤ U₁ := le_trans h_subset_hyp_188 (le_trans inf_le_left (le_trans inf_le_left inf_le_right))
  have h_le_hyp_3426 : V ≤ U₂ := le_trans h_subset_hyp_188 (le_trans inf_le_left inf_le_right)
  have h_le_hyp_7968 : V ≤ W₂ := le_trans h_subset_hyp_188 inf_le_right
  have h_step_hyp_5504 : idealSchemeIdealDef_4 H₁ V = (c'.core_arithmetic_prop_of_inj_lem hVU').mvpolyPolyIdealDef_54 {j₀} :=
    schemes_curves_eq_of_ideal_lem_314 hVU' c' H₁ {j₀} h_step_hyp_60224
  have val_fld_5684 : IsIdealSchemePropPred18 (c'.core_arithmetic_prop_of_inj_lem hVU') γ N := by
    intro i hi
    refine ⟨?_, ?_⟩
    · intro hnone
      exact schemes_curves_eq_of_ideal_scheme_lem_806 (N[i]'hi) hVU' ((h_step_hyp_7488 i hi).1 hnone)
    · intro j hj
      exact schemes_curves_eq_of_ideal_lem_314 hVU' c' (N[i]'hi) {j} ((h_step_hyp_7488 i hi).2 j hj)
  obtain ⟨g, hg⟩ : ∃ g : Γ(X, V), H₂.ideal ⟨V, hV⟩ = Ideal.span {g} := by
    refine ⟨(X.presheaf.map (homOfLE h_le_hyp_7968).op).hom f₂, ?_⟩
    have h2 := ideal_eq_of_scheme_lem_54 H₂ hW₂ hV h_le_hyp_7968 ({f₂} : Set Γ(X, W₂)) h_step_hyp_19290
    rwa [Set.image_singleton] at h2
  obtain ⟨diff_matrix_det_eq_lem, h_step_hyp_22242, h_step_hyp_24644⟩ :=
    schemes_curves_prop_of_ideal_supp_lem_10 hV (c'.core_arithmetic_prop_of_inj_lem hVU') hxV N γ
      H₂ g val_fld_5684 h_inj_hyp_192 (h_eq_hyp_28.2 x) hg h_supp_mem_hyp_52 h_step_hyp_16150
  have h_step_hyp_56888 :
      schemesCurvesDef_602 hV (c'.core_arithmetic_prop_of_inj_lem hVU') diff_matrix_det_eq_lem g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := h_step_hyp_24644
  obtain ⟨c'', h_step_hyp_41062, h_step_hyp_31802, hpd⟩ : ∃ c'' : SchemesCurvesNs632 p V n',
      c''.artinGaloisDef_50 j₀ = (c'.core_arithmetic_prop_of_inj_lem hVU').artinGaloisDef_50 j₀ ∧
      (∀ j : Fin n', (∃ i : ℕ, i < N.length ∧ γ i = some j) →
        c''.artinGaloisDef_50 j = (c'.core_arithmetic_prop_of_inj_lem hVU').artinGaloisDef_50 j) ∧
      schemesCurvesDef_602 hV c'' j₀ g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    by_cases h0 : schemesCurvesDef_602 hV (c'.core_arithmetic_prop_of_inj_lem hVU') j₀ g ∈
        (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
    · have coeff_ne_zero_of_val_lem : j₀ ≠ diff_matrix_det_eq_lem := by
        intro hh
        rw [hh] at h0
        exact h_step_hyp_56888 h0
      obtain ⟨c'', -, h_step_hyp_59028, hderiv, -⟩ :=
        schemes_curves_ne_lem_48 hV (c'.core_arithmetic_prop_of_inj_lem hVU') j₀ diff_matrix_det_eq_lem coeff_ne_zero_of_val_lem (1 : k)
      refine ⟨c'', h_step_hyp_59028 j₀ coeff_ne_zero_of_val_lem, ?_, ?_⟩
      · rintro j ⟨i, hi, h_eq_hyp_1808⟩
        refine h_step_hyp_59028 j ?_
        intro h_lt_hyp_170
        exact h_step_hyp_22242 i hi (by rw [h_eq_hyp_1808, h_lt_hyp_170])
      · rw [hderiv g, map_one, one_mul]
        intro hmem
        apply h_step_hyp_56888
        have heq : schemesCurvesDef_602 hV (c'.core_arithmetic_prop_of_inj_lem hVU') diff_matrix_det_eq_lem g
            = schemesCurvesDef_602 hV (c'.core_arithmetic_prop_of_inj_lem hVU') j₀ g
              - (schemesCurvesDef_602 hV (c'.core_arithmetic_prop_of_inj_lem hVU') j₀ g
                 - schemesCurvesDef_602 hV (c'.core_arithmetic_prop_of_inj_lem hVU') diff_matrix_det_eq_lem g) := by ring
        rw [heq]
        exact Submodule.sub_mem _ h0 hmem
    · exact ⟨c'.core_arithmetic_prop_of_inj_lem hVU', rfl, fun j _ => rfl, h0⟩
  have h_step_hyp_12062 : idealSchemeIdealDef_4 H₁ V = c''.mvpolyPolyIdealDef_54 {j₀} :=
    schemes_curves_eq_of_ideal_scheme_lem_686 hV (c'.core_arithmetic_prop_of_inj_lem hVU') c'' j₀ h_step_hyp_41062 H₁ h_step_hyp_5504
  have h_step_hyp_54876 : IsIdealSchemePropPred18 c'' γ N := by
    intro i hi
    refine ⟨(val_fld_5684 i hi).1, ?_⟩
    intro j hj
    exact schemes_curves_eq_of_ideal_scheme_lem_686 hV (c'.core_arithmetic_prop_of_inj_lem hVU') c'' j
      (h_step_hyp_31802 j ⟨i, hi, hj⟩) (N[i]'hi) ((val_fld_5684 i hi).2 j hj)
  obtain ⟨V', hV', h_le_hyp_8312, h_mem_hyp_364, c₂, h_step_hyp_61944, h_step_hyp_7590⟩ :=
    schemes_curves_prop_lem_732 hV c'' hxV j₀ g hpd
  have h_step_hyp_37396 : idealSchemeIdealDef_4 H₁ V' = (c''.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).mvpolyPolyIdealDef_54 {j₀} :=
    schemes_curves_eq_of_ideal_lem_314 h_le_hyp_8312 c'' H₁ {j₀} h_step_hyp_12062
  have h_step_hyp_13150 : H₁.ideal ⟨V', hV'⟩ = Ideal.span {(c''.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).artinGaloisDef_50 j₀} := by
    have h1 := (c''.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).ideal_eq_lem_158 hV' H₁ {j₀} h_step_hyp_37396
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have h_step_hyp_14818 : H₂.ideal ⟨V', hV'⟩ = Ideal.span {c₂.artinGaloisDef_50 j₀} := by
    have h2 := ideal_eq_of_scheme_lem_54 H₂ hV hV' h_le_hyp_8312 ({g} : Set Γ(X, V)) hg
    rw [Set.image_singleton] at h2
    rw [h2, h_step_hyp_61944]
  have h_step_hyp_24570 : idealSchemeIdealDef_4 H₂ V' = c₂.mvpolyPolyIdealDef_54 {j₀} := by
    refine schemes_curves_eq_of_ideal_scheme_lem_210 hV' c₂ H₂ {j₀} ?_
    rw [h_step_hyp_14818, Finset.coe_singleton, Set.image_singleton]
  have h_step_hyp_14524 : IsIdealSchemePropPred16 k p A μ (c''.core_arithmetic_prop_of_inj_lem h_le_hyp_8312) j₀ := by
    rw [schemes_curves_iff_of_ideal_lem_32 k p A μ hV' (c''.core_arithmetic_prop_of_inj_lem h_le_hyp_8312) j₀]
    have h1 : H₁.ideal ⟨V', hV'⟩ ≤ (idealIdealDef_2 k p A μ).ideal ⟨V', hV'⟩ :=
      schemes_curves_le_of_ideal_scheme_lem_68 k p H₁ (idealIdealDef_2 k p A μ) hU₁ hV'
        (le_trans h_le_hyp_8312 h_le_hyp_1590) hM₁
    refine h1 ?_
    rw [h_step_hyp_13150]
    exact Ideal.mem_span_singleton_self _
  have h_step_hyp_53810 : IsIdealSchemePropPred16 k p A μ c₂ j₀ := by
    rw [schemes_curves_iff_of_ideal_lem_32 k p A μ hV' c₂ j₀]
    have h1 : H₂.ideal ⟨V', hV'⟩ ≤ (idealIdealDef_2 k p A μ).ideal ⟨V', hV'⟩ :=
      schemes_curves_le_of_ideal_scheme_lem_68 k p H₂ (idealIdealDef_2 k p A μ) hU₂ hV'
        (le_trans h_le_hyp_8312 h_le_hyp_3426) hM₂
    refine h1 ?_
    rw [h_step_hyp_14818]
    exact Ideal.mem_span_singleton_self _
  have h_step_hyp_16940 : (X.presheaf.germ V' x h_mem_hyp_364).hom ((c''.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).artinGaloisDef_50 j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : (c''.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).artinGaloisDef_50 j₀ ∈ H₁.ideal ⟨V', hV'⟩ := by
      rw [h_step_hyp_13150]
      exact Ideal.mem_span_singleton_self _
    have h2 := schemes_curves_mem_of_ideal_lem_86 H₁ x ⟨V', hV'⟩ h_mem_hyp_364 hmem
    exact (ideal_supp_iff_lem H₁ x).mp h_supp_mem_hyp_10 h2
  have h_step_hyp_1246 : (X.presheaf.germ V' x h_mem_hyp_364).hom (c₂.artinGaloisDef_50 j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : c₂.artinGaloisDef_50 j₀ ∈ H₂.ideal ⟨V', hV'⟩ := by
      rw [h_step_hyp_14818]
      exact Ideal.mem_span_singleton_self _
    have h2 := schemes_curves_mem_of_ideal_lem_86 H₂ x ⟨V', hV'⟩ h_mem_hyp_364 hmem
    exact (ideal_supp_iff_lem H₂ x).mp h_supp_mem_hyp_52 h2
  have h_step_hyp_10212 : ∀ j : Fin n', j ≠ j₀ → c₂.artinGaloisDef_50 j = (c''.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).artinGaloisDef_50 j := by
    intro j hj
    rw [h_step_hyp_7590 j hj, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_524 c'' h_le_hyp_8312 j]
  have h_step_hyp_46014 : ∀ i : ℕ, ∀ hi : i < N.length,
      (γ i = none → idealSchemeIdealDef_4 (N[i]'hi) V' = ⊤) ∧
        ∀ j : Fin n', γ i = some j →
          idealSchemeIdealDef_4 (N[i]'hi) V' = (c''.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).mvpolyPolyIdealDef_54 {j} := by
    intro i hi
    refine ⟨fun hn => schemes_curves_eq_of_ideal_scheme_lem_806 (N[i]'hi) h_le_hyp_8312 ((h_step_hyp_54876 i hi).1 hn), ?_⟩
    intro j hj
    exact schemes_curves_eq_of_ideal_lem_314 h_le_hyp_8312 c'' (N[i]'hi) {j} ((h_step_hyp_54876 i hi).2 j hj)
  exact ⟨V', hV', h_mem_hyp_364, n', c''.core_arithmetic_prop_of_inj_lem h_le_hyp_8312, c₂, γ, j₀, h_step_hyp_37396, h_step_hyp_24570, h_step_hyp_14524, h_step_hyp_53810,
    h_step_hyp_16940, h_step_hyp_1246, h_step_hyp_10212, h_step_hyp_46014, h_inj_hyp_192, h_step_hyp_30856⟩

end Compare

end SchemesCurvesNs936
