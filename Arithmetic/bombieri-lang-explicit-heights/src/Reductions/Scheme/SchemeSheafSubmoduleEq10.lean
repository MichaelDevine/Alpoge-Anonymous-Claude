import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafDerivation2
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdealEq2
import Reductions.Scheme.SchemeSheafDerivationEq2
import Reductions.Scheme.SchemeSheafMvpolyEq6
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafMvpolyEq11
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafKaehlerEq
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

section Compare

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

private theorem eq_of_scheme_lem_259 (X : Scheme.{u}) {A B : (X.Opens)ᵒᵖ} (g₁ g₂ : A ⟶ B) :
    X.presheaf.map g₁ = X.presheaf.map g₂ :=
  congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

private theorem eq_of_scheme_lem_514 {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    (w : Γ(U.toScheme, ⊤)) :
    V.topIso.hom.hom ((X.homOfLE h).appTop.hom w)
      = (X.presheaf.map (homOfLE h).op).hom (U.topIso.hom.hom w) := by
  have key : (X.homOfLE h).appTop ≫ V.topIso.hom
      = U.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
    simp
    exact Eq.trans (X.presheaf.map_comp _ _).symm
      (Eq.trans (eq_of_scheme_lem_259 X _ _) (X.presheaf.map_comp _ _))
  have h2 := congrArg (fun f : Γ(U.toScheme, ⊤) ⟶ Γ(X, V) => CommRingCat.Hom.hom f w) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

private theorem mem_of_scheme_sheaf_lem_41 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    {y : Γ(X, U)} (hy : y ∈ D.ideal ⟨U, hU⟩) :
    (X.presheaf.map (homOfLE h).op).hom y ∈ D.ideal ⟨V, hV⟩ := by
  have hcomap : D.ideal ⟨U, hU⟩
      ≤ (D.ideal ⟨V, hV⟩).comap (X.presheaf.map (homOfLE h).op).hom :=
    D.ideal_le_comap_ideal h
  exact hcomap hy

private theorem le_of_scheme_sheaf_lem_42 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D E : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (hDE : D.ideal ⟨U, hU⟩ ≤ E.ideal ⟨U, hU⟩) : D.ideal ⟨V, hV⟩ ≤ E.ideal ⟨V, hV⟩ := by
  let _ : Algebra k Γ(X, U) := schemeDef_172 k p U
  have : IsNoetherianRing Γ(X, U) :=
    aux_lem_14163 k p ⟨U, hU⟩ (alg_hom_eq_of_scheme_lem_2 k p U)
  obtain ⟨s, hs⟩ : (D.ideal ⟨U, hU⟩).FG := IsNoetherian.noetherian _
  have hs' : Ideal.span (↑s : Set Γ(X, U)) = D.ideal ⟨U, hU⟩ := hs
  have h_step_26873 : D.ideal ⟨V, hV⟩
      = Ideal.span ((X.presheaf.map (homOfLE h).op).hom '' (↑s : Set Γ(X, U))) :=
    ideal_eq_of_scheme_sheaf_lem_8 D hU hV h (↑s : Set Γ(X, U)) hs'.symm
  rw [h_step_26873, Ideal.span_le]
  rintro _ ⟨y, hy, rfl⟩
  have h_step_27721 : y ∈ D.ideal ⟨U, hU⟩ := by
    rw [← hs']
    exact Ideal.subset_span hy
  exact mem_of_scheme_sheaf_lem_41 k p E hU hV h (hDE h_step_27721)

private theorem eq_of_scheme_sheaf_lem_234 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c c' : AuxNs4495 p V n) (j : Fin n) (h_step_40667 : c'.aux_sym_271 j = c.aux_sym_271 j)
    (D : X.IdealSheafData) (hD : schemeSheafComapDef_13 D V = c.finsetDef_119 {j}) :
    schemeSheafComapDef_13 D V = c'.finsetDef_119 {j} := by
  have h1 : D.ideal ⟨V, hV⟩
      = Ideal.span (c.aux_sym_271 '' ((({j} : Finset (Fin n))) : Set (Fin n))) :=
    c.ideal_eq_of_sheaf_finset_lem hV D {j} hD
  refine eq_of_scheme_sheaf_lem_72 hV c' D {j} ?_
  rw [h1, Finset.coe_singleton, Set.image_singleton, Set.image_singleton, h_step_40667]

theorem local_ring_option_lt_of_sheaf_lem (A : X.IdealSheafData) {μ : ℕ}
    (hμ : 1 ≤ μ) (N : List X.IdealSheafData) (H₁ H₂ : X.IdealSheafData)
    (h_step_40047 : AuxNs918 p (H₁ :: N)) (h_step_28885 : AuxNs918 p (H₂ :: N))
    (hadm₁ : AuxNs4589 k p A μ H₁)
    (hadm₂ : AuxNs4589 k p A μ H₂)
    (x : X) (hx : x ∈ aux_sym_2398 A μ) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hxV : x ∈ V) (n : ℕ) (c₁ : AuxNs4495 p V n)
      (c₂ : AuxNs4495 p V n) (γ : ℕ → Option (Fin n)) (j₀ : Fin n),
      schemeSheafComapDef_13 H₁ V = c₁.finsetDef_119 {j₀} ∧
      schemeSheafComapDef_13 H₂ V = c₂.finsetDef_119 {j₀} ∧
      sheafDef_23 k p A μ c₁ j₀ ∧
      sheafDef_23 k p A μ c₂ j₀ ∧
      (X.presheaf.germ V x hxV).hom (c₁.aux_sym_271 j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (X.presheaf.germ V x hxV).hom (c₂.aux_sym_271 j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (∀ j : Fin n, j ≠ j₀ → c₂.aux_sym_271 j = c₁.aux_sym_271 j) ∧
      (∀ i : ℕ, ∀ hi : i < N.length,
        (γ i = none → schemeSheafComapDef_13 (N[i]'hi) V = ⊤) ∧
          ∀ j : Fin n, γ i = some j → schemeSheafComapDef_13 (N[i]'hi) V = c₁.finsetDef_119 {j}) ∧
      (∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
        γ i = some j → γ i' = some j → i = i') ∧
      (∀ i : ℕ, γ i ≠ some j₀) := by
  classical
  have h_step_10823 : x ∈ H₁.support := hadm₁.subset_of_sheaf_lem hμ hx
  have h_step_31092 : x ∈ H₂.support := hadm₂.subset_of_sheaf_lem hμ hx
  obtain ⟨U₁, hU₁, h_step_13484, h_step_18199⟩ := (iff_of_sheaf_lem_10 k p A μ H₁).mp hadm₁ x
  obtain ⟨n₁, d₁, i₁, h_step_36887, h_step_8375⟩ :
      ∃ (n : ℕ) (c : AuxNs4495 p U₁ n) (j : Fin n),
        schemeSheafComapDef_13 H₁ U₁ = c.finsetDef_119 {j} ∧ sheafDef_23 k p A μ c j := by
    rcases h_step_18199 with ⟨hdisj, -⟩ | hc
    · exact absurd h_step_13484 (Set.disjoint_left.mp hdisj hx)
    · exact hc
  obtain ⟨U₂, hU₂, h_step_16853, h_step_53750⟩ := (iff_of_sheaf_lem_10 k p A μ H₂).mp hadm₂ x
  obtain ⟨n₂, d₂, i₂, h_step_55479, h_step_45433⟩ :
      ∃ (n : ℕ) (c : AuxNs4495 p U₂ n) (j : Fin n),
        schemeSheafComapDef_13 H₂ U₂ = c.finsetDef_119 {j} ∧ sheafDef_23 k p A μ c j := by
    rcases h_step_53750 with ⟨hdisj, -⟩ | hc
    · exact absurd h_step_16853 (Set.disjoint_left.mp hdisj hx)
    · exact hc
  have hM₁ : H₁.ideal ⟨U₁, hU₁⟩ ≤ (sheafDef_2 k p A μ).ideal ⟨U₁, hU₁⟩ := by
    have h1 : H₁.ideal ⟨U₁, hU₁⟩
        = Ideal.span (d₁.aux_sym_271 '' ((({i₁} : Finset (Fin n₁))) : Set (Fin n₁))) :=
      d₁.ideal_eq_of_sheaf_finset_lem hU₁ H₁ {i₁} h_step_36887
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (iff_of_sheaf_lem_14 k p A μ hU₁ d₁ i₁).mp h_step_8375
  have hM₂ : H₂.ideal ⟨U₂, hU₂⟩ ≤ (sheafDef_2 k p A μ).ideal ⟨U₂, hU₂⟩ := by
    have h1 : H₂.ideal ⟨U₂, hU₂⟩
        = Ideal.span (d₂.aux_sym_271 '' ((({i₂} : Finset (Fin n₂))) : Set (Fin n₂))) :=
      d₂.ideal_eq_of_sheaf_finset_lem hU₂ H₂ {i₂} h_step_55479
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (iff_of_sheaf_lem_14 k p A μ hU₂ d₂ i₂).mp h_step_45433
  have h_step_22246 := (iff_of_scheme_sheaf_lem_39 p (H₁ :: N)).mp h_step_40047
  have h_step_243 := (iff_of_scheme_sheaf_lem_39 p (H₂ :: N)).mp h_step_28885
  have h_step_38766 : AuxNs5008 H₂ :=
    ((iff_of_scheme_sheaf_lem_36 p H₂).mp (h_step_243.1 H₂ (by simp))).1
  obtain ⟨⟨W₂, hW₂⟩, f₂, h_step_6049, -, h_step_17058⟩ := h_step_38766 x
  obtain ⟨W, hxW, m₀, c₀, a, hainj, h_step_12369, h_step_10605⟩ := (h_step_22246.2 x).aux_lem_7012
  obtain ⟨V₀, h_step_50012, h_step_13058, h_step_32949⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxW
  have h_step_47763 : IsAffineOpen V₀ := h_step_50012
  have h_step_33601 : ∀ i : ℕ, ∀ hi : i < (H₁ :: N).length,
      (a i = none → schemeSheafComapDef_13 ((H₁ :: N)[i]'hi) V₀ = ⊤) ∧
        ∀ j : Fin m₀, a i = some j →
          schemeSheafComapDef_13 ((H₁ :: N)[i]'hi) V₀ = (c₀.aux_decl_105 h_step_32949).finsetDef_119 {j} := by
    intro i hi
    refine ⟨fun hn => eq_of_scheme_sheaf_lem_278 _ h_step_32949 (h_step_12369 i hi hn), ?_⟩
    intro j hj
    exact eq_of_sheaf_finset_lem_3 h_step_32949 c₀ _ {j} (h_step_10605 i hi j hj)
  have h_step_4274 : ∀ i i' : ℕ, i < (H₁ :: N).length → i' < (H₁ :: N).length →
      ∀ j : Fin m₀, a i = some j → a i' = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    exact hainj i hi i' hi' j h1 h2
  obtain ⟨U', hU', h_step_10222, n', c', a', h_step_18479, h_step_21209, h_step_54727⟩ :=
    option_lt_of_sheaf_list_lem (H₁ :: N) x V₀ h_step_47763 h_step_13058 (c₀.aux_decl_105 h_step_32949) a h_step_33601 h_step_4274
  have h_step_14694 : 0 < (H₁ :: N).length := by simp
  obtain ⟨j₀, aux_sym_1391⟩ : ∃ t : Fin n', a' 0 = some t := by
    cases h0 : a' 0 with
    | none =>
      exfalso
      have htop := (h_step_18479 0 h_step_14694).1 h0
      simp only [List.getElem_cons_zero] at htop
      exact of_scheme_sheaf_lem_19 H₁ U' htop x h_step_10222 h_step_10823
    | some t => exact ⟨t, rfl⟩
  have h_step_53305 : schemeSheafComapDef_13 H₁ U' = c'.finsetDef_119 {j₀} := by
    have h1 := (h_step_18479 0 h_step_14694).2 j₀ aux_sym_1391
    simpa only [List.getElem_cons_zero] using h1
  obtain ⟨γ, h_step_50626, h_step_40583⟩ :
      ∃ γ : ℕ → Option (Fin n'),
        (∀ i : ℕ, i < N.length → γ i = a' (i + 1)) ∧
        (∀ i : ℕ, ¬ i < N.length → γ i = none) :=
    ⟨fun i => if i < N.length then a' (i + 1) else none, fun i hi => if_pos hi,
      fun i hi => if_neg hi⟩
  have h_step_32172 : optionDef_7 γ N.length := by
    intro i i' hi hi' j hj hj'
    rw [h_step_50626 i hi] at hj
    rw [h_step_50626 i' hi'] at hj'
    have h1 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h2 : i' + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h3 := h_step_21209 (i + 1) (i' + 1) h1 h2 j hj hj'
    omega
  have h_step_27237 : ∀ i : ℕ, γ i ≠ some j₀ := by
    intro i hcon
    by_cases hi : i < N.length
    · rw [h_step_50626 i hi] at hcon
      have h1 : i + 1 < (H₁ :: N).length := by
        simp only [List.length_cons]
        omega
      have h3 := h_step_21209 (i + 1) 0 h1 h_step_14694 j₀ hcon aux_sym_1391
      omega
    · rw [h_step_40583 i hi] at hcon
      exact Option.some_ne_none j₀ hcon.symm
  have h_step_6570 : schemeSheafListDef_40 c' γ N := by
    intro i hi
    have h_step_36107 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h_step_29053 : (H₁ :: N)[i + 1]'h_step_36107 = N[i]'hi := by simp
    refine ⟨?_, ?_⟩
    · intro hnone
      have ha' : a' (i + 1) = none := by
        rw [← h_step_50626 i hi]
        exact hnone
      have htop := (h_step_18479 (i + 1) h_step_36107).1 ha'
      rw [h_step_29053] at htop
      exact htop
    · intro j hj
      have ha' : a' (i + 1) = some j := by
        rw [← h_step_50626 i hi]
        exact hj
      have h2 := (h_step_18479 (i + 1) h_step_36107).2 j ha'
      rw [h_step_29053] at h2
      exact h2
  have h_step_14239 : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n',
      γ i = some j → x ∈ (N[i]'hi).support := by
    intro i hi j hj
    have h_step_36107 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have ha' : a' (i + 1) = some j := by
      rw [← h_step_50626 i hi]
      exact hj
    have h2 := (h_step_6570 i hi).2 j hj
    have h_step_30888 : (N[i]'hi).ideal ⟨U', hU'⟩ = Ideal.span {c'.aux_sym_271 j} := by
      have h3 := c'.ideal_eq_of_sheaf_finset_lem hU' (N[i]'hi) {j} h2
      rwa [Finset.coe_singleton, Set.image_singleton] at h3
    refine mem_of_scheme_sheaf_lem_3 (N[i]'hi) hU' h_step_10222 ?_
    rw [h_step_30888, Ideal.span_le, Set.singleton_subset_iff]
    exact h_step_54727 (i + 1) h_step_36107 j ha'
  obtain ⟨V, h_step_13759, hxV, h_step_38991⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ U' ⊓ U₁ ⊓ U₂ ⊓ W₂ from ⟨⟨⟨h_step_10222, h_step_13484⟩, h_step_16853⟩, h_step_6049⟩)
  have hV : IsAffineOpen V := h_step_13759
  have hVU' : V ≤ U' := le_trans h_step_38991 (le_trans inf_le_left (le_trans inf_le_left inf_le_left))
  have h_step_5927 : V ≤ U₁ := le_trans h_step_38991 (le_trans inf_le_left (le_trans inf_le_left inf_le_right))
  have h_step_12475 : V ≤ U₂ := le_trans h_step_38991 (le_trans inf_le_left inf_le_right)
  have h_step_28550 : V ≤ W₂ := le_trans h_step_38991 inf_le_right
  have h_step_4838 : schemeSheafComapDef_13 H₁ V = (c'.aux_decl_105 hVU').finsetDef_119 {j₀} :=
    eq_of_sheaf_finset_lem_3 hVU' c' H₁ {j₀} h_step_53305
  have aux_sym_9320 : schemeSheafListDef_40 (c'.aux_decl_105 hVU') γ N := by
    intro i hi
    refine ⟨?_, ?_⟩
    · intro hnone
      exact eq_of_scheme_sheaf_lem_278 (N[i]'hi) hVU' ((h_step_6570 i hi).1 hnone)
    · intro j hj
      exact eq_of_sheaf_finset_lem_3 hVU' c' (N[i]'hi) {j} ((h_step_6570 i hi).2 j hj)
  obtain ⟨g, hg⟩ : ∃ g : Γ(X, V), H₂.ideal ⟨V, hV⟩ = Ideal.span {g} := by
    refine ⟨(X.presheaf.map (homOfLE h_step_28550).op).hom f₂, ?_⟩
    have h2 := ideal_eq_of_scheme_sheaf_lem_8 H₂ hW₂ hV h_step_28550 ({f₂} : Set Γ(X, W₂)) h_step_17058
    rwa [Set.image_singleton] at h2
  obtain ⟨aux_sym_1282, h_step_19670, h_step_21810⟩ :=
    of_sheaf_ideal_lem hV (c'.aux_decl_105 hVU') hxV N γ
      H₂ g aux_sym_9320 h_step_32172 (h_step_243.2 x) hg h_step_31092 h_step_14239
  have h_step_50353 :
      mvpolyDef_235 hV (c'.aux_decl_105 hVU') aux_sym_1282 g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := h_step_21810
  obtain ⟨c'', h_step_36258, h_step_28047, hpd⟩ : ∃ c'' : AuxNs4495 p V n',
      c''.aux_sym_271 j₀ = (c'.aux_decl_105 hVU').aux_sym_271 j₀ ∧
      (∀ j : Fin n', (∃ i : ℕ, i < N.length ∧ γ i = some j) →
        c''.aux_sym_271 j = (c'.aux_decl_105 hVU').aux_sym_271 j) ∧
      mvpolyDef_235 hV c'' j₀ g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    by_cases h0 : mvpolyDef_235 hV (c'.aux_decl_105 hVU') j₀ g ∈
        (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
    · have aux_sym_8036 : j₀ ≠ aux_sym_1282 := by
        intro hh
        rw [hh] at h0
        exact h_step_50353 h0
      obtain ⟨c'', -, h_step_52243, hderiv, -⟩ :=
        aux_ne_lem_164 hV (c'.aux_decl_105 hVU') j₀ aux_sym_1282 aux_sym_8036 (1 : k)
      refine ⟨c'', h_step_52243 j₀ aux_sym_8036, ?_, ?_⟩
      · rintro j ⟨i, hi, h_step_10321⟩
        refine h_step_52243 j ?_
        intro h_step_4516
        exact h_step_19670 i hi (by rw [h_step_10321, h_step_4516])
      · rw [hderiv g, map_one, one_mul]
        intro hmem
        apply h_step_50353
        have heq : mvpolyDef_235 hV (c'.aux_decl_105 hVU') aux_sym_1282 g
            = mvpolyDef_235 hV (c'.aux_decl_105 hVU') j₀ g
              - (mvpolyDef_235 hV (c'.aux_decl_105 hVU') j₀ g
                 - mvpolyDef_235 hV (c'.aux_decl_105 hVU') aux_sym_1282 g) := by ring
        rw [heq]
        exact Submodule.sub_mem _ h0 hmem
    · exact ⟨c'.aux_decl_105 hVU', rfl, fun j _ => rfl, h0⟩
  have h_step_10626 : schemeSheafComapDef_13 H₁ V = c''.finsetDef_119 {j₀} :=
    eq_of_scheme_sheaf_lem_234 hV (c'.aux_decl_105 hVU') c'' j₀ h_step_36258 H₁ h_step_4838
  have h_step_48584 : schemeSheafListDef_40 c'' γ N := by
    intro i hi
    refine ⟨(aux_sym_9320 i hi).1, ?_⟩
    intro j hj
    exact eq_of_scheme_sheaf_lem_234 hV (c'.aux_decl_105 hVU') c'' j
      (h_step_28047 j ⟨i, hi, hj⟩) (N[i]'hi) ((aux_sym_9320 i hi).2 j hj)
  obtain ⟨V', hV', h_step_29783, h_step_4201, c₂, h_step_54843, h_step_6655⟩ :=
    aux_lem_15170 hV c'' hxV j₀ g hpd
  have h_step_33015 : schemeSheafComapDef_13 H₁ V' = (c''.aux_decl_105 h_step_29783).finsetDef_119 {j₀} :=
    eq_of_sheaf_finset_lem_3 h_step_29783 c'' H₁ {j₀} h_step_10626
  have h_step_11600 : H₁.ideal ⟨V', hV'⟩ = Ideal.span {(c''.aux_decl_105 h_step_29783).aux_sym_271 j₀} := by
    have h1 := (c''.aux_decl_105 h_step_29783).ideal_eq_of_sheaf_finset_lem hV' H₁ {j₀} h_step_33015
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have h_step_13068 : H₂.ideal ⟨V', hV'⟩ = Ideal.span {c₂.aux_sym_271 j₀} := by
    have h2 := ideal_eq_of_scheme_sheaf_lem_8 H₂ hV hV' h_step_29783 ({g} : Set Γ(X, V)) hg
    rw [Set.image_singleton] at h2
    rw [h2, h_step_54843]
  have h_step_21751 : schemeSheafComapDef_13 H₂ V' = c₂.finsetDef_119 {j₀} := by
    refine eq_of_scheme_sheaf_lem_72 hV' c₂ H₂ {j₀} ?_
    rw [h_step_13068, Finset.coe_singleton, Set.image_singleton]
  have h_step_12809 : sheafDef_23 k p A μ (c''.aux_decl_105 h_step_29783) j₀ := by
    rw [iff_of_sheaf_lem_14 k p A μ hV' (c''.aux_decl_105 h_step_29783) j₀]
    have h1 : H₁.ideal ⟨V', hV'⟩ ≤ (sheafDef_2 k p A μ).ideal ⟨V', hV'⟩ :=
      le_of_scheme_sheaf_lem_42 k p H₁ (sheafDef_2 k p A μ) hU₁ hV'
        (le_trans h_step_29783 h_step_5927) hM₁
    refine h1 ?_
    rw [h_step_11600]
    exact Ideal.mem_span_singleton_self _
  have h_step_47626 : sheafDef_23 k p A μ c₂ j₀ := by
    rw [iff_of_sheaf_lem_14 k p A μ hV' c₂ j₀]
    have h1 : H₂.ideal ⟨V', hV'⟩ ≤ (sheafDef_2 k p A μ).ideal ⟨V', hV'⟩ :=
      le_of_scheme_sheaf_lem_42 k p H₂ (sheafDef_2 k p A μ) hU₂ hV'
        (le_trans h_step_29783 h_step_12475) hM₂
    refine h1 ?_
    rw [h_step_13068]
    exact Ideal.mem_span_singleton_self _
  have h_step_14932 : (X.presheaf.germ V' x h_step_4201).hom ((c''.aux_decl_105 h_step_29783).aux_sym_271 j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : (c''.aux_decl_105 h_step_29783).aux_sym_271 j₀ ∈ H₁.ideal ⟨V', hV'⟩ := by
      rw [h_step_11600]
      exact Ideal.mem_span_singleton_self _
    have h2 := mem_of_sheaf_lem_7 H₁ x ⟨V', hV'⟩ h_step_4201 hmem
    exact (local_ring_iff_of_sheaf_lem H₁ x).mp h_step_10823 h2
  have h_step_1063 : (X.presheaf.germ V' x h_step_4201).hom (c₂.aux_sym_271 j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : c₂.aux_sym_271 j₀ ∈ H₂.ideal ⟨V', hV'⟩ := by
      rw [h_step_13068]
      exact Ideal.mem_span_singleton_self _
    have h2 := mem_of_sheaf_lem_7 H₂ x ⟨V', hV'⟩ h_step_4201 hmem
    exact (local_ring_iff_of_sheaf_lem H₂ x).mp h_step_31092 h2
  have h_step_8983 : ∀ j : Fin n', j ≠ j₀ → c₂.aux_sym_271 j = (c''.aux_decl_105 h_step_29783).aux_sym_271 j := by
    intro j hj
    rw [h_step_6655 j hj, AuxNs4495.eq_of_scheme_lem_239 c'' h_step_29783 j]
  have h_step_40621 : ∀ i : ℕ, ∀ hi : i < N.length,
      (γ i = none → schemeSheafComapDef_13 (N[i]'hi) V' = ⊤) ∧
        ∀ j : Fin n', γ i = some j →
          schemeSheafComapDef_13 (N[i]'hi) V' = (c''.aux_decl_105 h_step_29783).finsetDef_119 {j} := by
    intro i hi
    refine ⟨fun hn => eq_of_scheme_sheaf_lem_278 (N[i]'hi) h_step_29783 ((h_step_48584 i hi).1 hn), ?_⟩
    intro j hj
    exact eq_of_sheaf_finset_lem_3 h_step_29783 c'' (N[i]'hi) {j} ((h_step_48584 i hi).2 j hj)
  exact ⟨V', hV', h_step_4201, n', c''.aux_decl_105 h_step_29783, c₂, γ, j₀, h_step_33015, h_step_21751, h_step_12809, h_step_47626,
    h_step_14932, h_step_1063, h_step_8983, h_step_40621, h_step_32172, h_step_27237⟩

end Compare

end AuxNs6572
