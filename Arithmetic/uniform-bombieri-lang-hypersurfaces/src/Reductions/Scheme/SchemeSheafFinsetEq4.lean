import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationMem
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafKaehlerEq
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafIdealLe3
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList46
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.General.AuxSurjectiveLemmas
import Reductions.Scheme.SchemeSheafList27
import Reductions.Scheme.SchemeSheafListEq16
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList17
import Reductions.Scheme.SchemeSheafIdealEq11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListEq12
import Reductions.Scheme.SchemeSheafCompact2
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafRingHom21
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

private theorem eq_of_scheme_sheaf_lem_45 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (pp : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth pp]
    [AlgebraicGeometry.LocallyOfFiniteType pp] (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    schemeSheafDef_39 k pp I m = I := by
  subst hm
  exact eq_of_scheme_sheaf_lem_215 k pp I

private theorem of_scheme_sheaf_lem_40 {k : Type u} [Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    AuxNs6492.mk k X p I m E = AuxNs6492.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

private theorem aux_eq_lem_7053 (S : AuxNs6492.{u}) :
    (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).proj
        (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length ≫ S.aux_sym_535
      = S.aux_sym_535 :=
  Category.id_comp S.aux_sym_535

private theorem eq_of_sheaf_list_lem_31 (S : AuxNs6492.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).proj
        (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length ≫ S.aux_sym_535))
    (extra : List ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).obj
      (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (AuxNs3509.sheafListDef_2 S (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary) hft
      extra keep).aux_sym_535 = S.aux_sym_535 := by
  rw [AuxNs3509.eq_of_sheaf_list_lem_12]
  exact aux_eq_lem_7053 S

private theorem eq_of_sheaf_list_lem_8 (S : AuxNs6492.{u}) (hcz : CharZero S.base)
    (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).proj
        (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length ≫ S.aux_sym_535))
    (aux_sym_4595 : AlgebraicGeometry.Smooth
      ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).proj
        (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length ≫ S.aux_sym_535))
    (extra : List ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).obj
      (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (AuxNs3509.sheafListDef_2 S (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary) hft
      extra keep).ideal = S.ideal := by
  have := hcz
  have := hft
  have := aux_sym_4595
  rw [AuxNs1396.eq_of_sheaf_list_lem_25]
  exact Eq.trans
    (eq_of_scheme_sheaf_lem_45 S.base
      ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).proj
        (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length ≫ S.aux_sym_535)
      ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).ideal
        (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length) S.mult h1)
    (eq_of_scheme_sheaf_lem_127 S.aux_sym_535 S.ideal S.mult S.boundary
      (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length)

private theorem eq_of_sheaf_list_lem_21 (S : AuxNs6492.{u}) (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).proj
        (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length ≫ S.aux_sym_535))
    (extra : List ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).obj
      (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (AuxNs3509.sheafListDef_2 S (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary) hft
      extra keep).mult = 1 := by
  rw [AuxNs3509.eq_of_sheaf_list_lem_9, h1]
  exact aux_eq_lem_10377

private theorem eq_of_sheaf_list_lem_20 (S : AuxNs6492.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).proj
        (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length ≫ S.aux_sym_535))
    (extra : List ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).obj
      (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length).IdealSheafData) :
    (AuxNs3509.sheafListDef_2 S (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary) hft
      extra S.boundary.length).boundary = extra := by
  have hB : (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).boundary
      (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length = S.boundary :=
    eq_of_scheme_sheaf_lem_152 S.aux_sym_535 S.ideal S.mult S.boundary
      (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length
  have h_step_31071 : List.drop S.boundary.length
      ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).boundary
        (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length) = [] := by
    rw [hB]
    simp
  rw [AuxNs3509.eq_of_sheaf_list_lem, h_step_31071]
  exact List.append_nil extra

private theorem of_scheme_sheaf_lem_156 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : AuxNs3839
      ((schemeSheafListDef_45 p I m E).proj (schemeSheafListDef_45 p I m E).toAuxStruct155.length ≫ p)
      ((schemeSheafListDef_45 p I m E).ideal (schemeSheafListDef_45 p I m E).toAuxStruct155.length) m
      ((schemeSheafListDef_45 p I m E).boundary (schemeSheafListDef_45 p I m E).toAuxStruct155.length))
    (hinv : SchemeSheafListStruct6.{u}) :
    ((schemeSheafListDef_45 p I m E).auxDef_279 t hinv).auxDef_203.AuxNs202 t.auxDef_203 := by
  have h_step_7688 := AuxNs3839.of_scheme_sheaf_lem_173 p I m E t hinv
  have e1 := AuxNs3839.aux_eq_lem_1731 ((schemeSheafListDef_45 p I m E).auxDef_279 t hinv)
  have e2 := AuxNs3839.aux_eq_lem_1731 t
  rw [e1, e2] at h_step_7688
  exact h_step_7688

private theorem eq_of_scheme_sheaf_lem_354 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData)
    (h_step_26621 : ∀ x : ↥P, aux_sym_9990 A x ≤ ((1 : ℕ) : ℕ∞)) :
    schemeSheafDef_53 k p A = ⊤ := by
  have hempty : aux_sym_2398 A 2 = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h2 : ((2 : ℕ) : ℕ∞) ≤ aux_sym_9990 A x := (iff_of_sheaf_lem_16 A 2 x).1 hx
    have h21 : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := le_trans h2 (h_step_26621 x)
    have h_step_33519 : (2 : ℕ) ≤ 1 := by exact_mod_cast h21
    omega
  have h := eq_of_scheme_sheaf_lem_209 k p A (r := 1) (m := 2) (by norm_num)
  rw [hempty] at h
  have h1 : aux_sym_2398 (schemeSheafDef_58 k p 1 A) 1 = ∅ := h
  have h_step_25556 : schemeSheafDef_53 k p A = schemeSheafDef_58 k p 1 A := rfl
  rw [h_step_25556]
  refine (AlgebraicGeometry.Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy1 : y ∈ aux_sym_2398 (schemeSheafDef_58 k p 1 A) 1 :=
    (iff_of_sheaf_lem_5 _ y).2 hy
  rw [h1] at hy1
  exact hy1

private theorem of_scheme_sheaf_lem_197 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : m = 1)
    (h_step_26621 : ∀ x : ↥P, aux_sym_9990 A x ≤ ((1 : ℕ) : ℕ∞)) :
    AuxNs5816 k p A m := by
  subst hm
  unfold AuxNs6572.AuxNs5816
  rw [eq_of_scheme_sheaf_lem_354 k p A h_step_26621]
  have aux_sym_2239 : sheafDef_2 k p A 1 = A := rfl
  rw [aux_sym_2239]
  simp

private theorem comap_eq_of_scheme_finset_lem_3 {X Y : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : Y.Opens} {n : ℕ} (c : AuxNs4495 p U n)
    (φ : (V : Scheme.{u}) ⟶ (U : Scheme.{u}))
    (hcs : (φ ≫ c.map) ≫ schemeDef_107 k n = V.ι ≫ q)
    (he : AlgebraicGeometry.Etale (φ ≫ c.map)) (S : Finset (Fin n)) :
    (⟨φ ≫ c.map, hcs, he⟩ : AuxNs4495 q V n).finsetDef_119 S = (c.finsetDef_119 S).comap φ := by
  rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, AuxNs4495.comap_eq_of_scheme_finset_lem_2]
  show (schemeSheafIdealDef k n S).comap (φ ≫ c.map)
      = ((schemeSheafIdealDef k n S).comap c.map).comap φ
  rw [Scheme.IdealSheafData.comap_comp]

theorem of_scheme_sheaf_lem_187 {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A D : P.IdealSheafData)
    (h_step_206 : ∀ x : ↥P, x ∈ D.support →
      ∃ (U : P.Opens) (n : ℕ) (c : AuxNs4495 p U n) (j : Fin n),
        x ∈ U ∧ schemeSheafComapDef_13 D U = c.finsetDef_119 ({j} : Finset (Fin n)))
    (hDA : D ≤ A) :
    AuxNs4589 k p A 1 D := by
  intro x
  by_cases hx : x ∈ D.support
  · obtain ⟨U, n, c, j, hxU, h_step_40667⟩ := h_step_206 x hx
    obtain ⟨V, h_step_24819, hxV, hVU⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧ V ≤ U :=
      exists_isAffineOpen_mem_and_subset hxU
    refine ⟨V, h_step_24819, hxV, Or.inr ⟨n, c.aux_decl_105 hVU, j, ?_, ?_⟩⟩
    · exact eq_of_sheaf_finset_lem_3 hVU c D ({j} : Finset (Fin n)) h_step_40667
    · rw [iff_of_sheaf_lem_15,
        ← eq_of_sheaf_finset_lem_3 hVU c D ({j} : Finset (Fin n)) h_step_40667,
        comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196]
      exact Scheme.IdealSheafData.comap_mono _ hDA
  · have hclosed : IsClosed ((D.support : Set ↥P)) := D.support.isClosed
    obtain ⟨V, h_step_24819, hxV, hVW⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧
          V ≤ (⟨((D.support : Set ↥P))ᶜ, hclosed.isOpen_compl⟩ : P.Opens) :=
      exists_isAffineOpen_mem_and_subset hx
    have hdisj : Disjoint ((D.support : Set ↥P)) ((V : Set ↥P)) := by
      rw [Set.disjoint_right]
      intro y hyV h_step_27721
      exact (hVW hyV) h_step_27721
    have htop : schemeSheafComapDef_13 D V = ⊤ :=
      (AuxNs6572.iff_of_scheme_sheaf_lem_37 _ _).mpr
        (fun y hyV h_step_27721 => Set.disjoint_left.mp hdisj h_step_27721 hyV)
    refine ⟨V, h_step_24819, hxV, Or.inl ⟨?_, htop⟩⟩
    rw [Set.disjoint_left]
    intro y hy hyV
    have h1 : y ∈ D.support :=
      (iff_of_sheaf_lem_11 D y).1
        (le_trans ((iff_of_sheaf_lem_11 A y).2 ((iff_of_sheaf_lem_5 A y).1 hy))
          (le_of_sheaf_lem_17 hDA y))
    exact (Set.disjoint_left.mp hdisj h1) hyV

theorem AuxNs4589.comap_of_scheme_sheaf_lem_51 {k : Type u} [Field k] [CharZero k]
    {P P' : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A H : P.IdealSheafData}
    (hH : AuxNs4589 k p A 1 H) (g : P' ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (hg : AuxNs2242.AuxNs6761 g) :
    AuxNs4589 k (g ≫ p) (A.comap g) 1 (H.comap g) := by
  have : AlgebraicGeometry.Smooth (g ≫ p) := inferInstance
  intro x'
  obtain ⟨U₀, h_step_34338, h_step_36207⟩ := hg x'
  have := h_step_36207
  obtain ⟨U, _, hxU, h_step_49023⟩ := hH (g.base x')
  have h_step_8622 : x' ∈ (g ⁻¹ᵁ U) := hxU
  obtain ⟨V, h_step_24819, hxV, hVW⟩ :
      ∃ V : P'.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x' ∈ V ∧ V ≤ U₀ ⊓ (g ⁻¹ᵁ U) :=
    exists_isAffineOpen_mem_and_subset (⟨h_step_34338, h_step_8622⟩ : x' ∈ U₀ ⊓ (g ⁻¹ᵁ U))
  have h_step_18281 : V ≤ U₀ := le_trans hVW inf_le_left
  have h_step_11375 : V ≤ (g ⁻¹ᵁ U) := le_trans hVW inf_le_right
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = P'.homOfLE h_step_11375 ≫ (g ∣_ U) := ⟨_, rfl⟩
  have hfac : V.ι ≫ g = φ ≫ U.ι := by
    rw [hφ, Category.assoc, morphismRestrict_ι, ← Category.assoc, P'.homOfLE_ι]
  have h_step_49103 : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ g) := by
    have hrw : V.ι ≫ g = P'.homOfLE h_step_18281 ≫ (U₀.ι ≫ g) := by
      rw [← Category.assoc, P'.homOfLE_ι]
    rw [hrw]
    infer_instance
  have : AlgebraicGeometry.IsOpenImmersion (φ ≫ U.ι) := by
    rw [← hfac]
    exact h_step_49103
  have : AlgebraicGeometry.IsOpenImmersion φ :=
    AlgebraicGeometry.IsOpenImmersion.of_comp φ U.ι
  have : AlgebraicGeometry.Etale φ := inferInstance
  have h_step_33232 : ∀ J : P.IdealSheafData,
      schemeSheafComapDef_13 (J.comap g) V = (schemeSheafComapDef_13 J U).comap φ := by
    intro J
    rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, hfac]
  refine ⟨V, h_step_24819, hxV, ?_⟩
  rcases h_step_49023 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_step_40667, aux_sym_2239⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [aux_sym_2465 k p g A 1, Set.disjoint_left]
      intro y hy hyV
      exact (Set.disjoint_left.mp hdisj hy) (h_step_11375 hyV)
    · rw [h_step_33232 H, htop]
      simp
  · have := c.fld_2378
    have hcs : (φ ≫ c.map) ≫ schemeDef_107 k n = V.ι ≫ (g ≫ p) := by
      rw [Category.assoc, c.fld_2632, ← Category.assoc, ← hfac, Category.assoc]
    have he : AlgebraicGeometry.Etale (φ ≫ c.map) := inferInstance
    refine Or.inr ⟨n, ⟨φ ≫ c.map, hcs, he⟩, j, ?_, ?_⟩
    · rw [h_step_33232 H, h_step_40667, comap_eq_of_scheme_finset_lem_3 c φ hcs he]
    · rw [iff_of_sheaf_lem_15, comap_eq_of_scheme_finset_lem_3 c φ hcs he, h_step_33232 A]
      exact Scheme.IdealSheafData.comap_mono _ ((iff_of_sheaf_lem_15 k p A c j).1 aux_sym_2239)

private theorem of_sheaf_list_lem_5 (h_step_14244 : AuxNs2545.{u})
    (S : AuxNs6492.{u}) (h_step_52900 : S.AuxNs91)
    (h_step_26621 : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).proj
        (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length ≫ S.aux_sym_535))
    (L : List ((schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).obj
      (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) (D : AuxNs6492.{u})
    (h_step_22825 : AuxNs3509.sheafListDef_2 S
      (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary) hft L keep = D)
    (h_step_23407 : D.AuxNs91) :
    ∀ h_step_32010 : AlgebraicGeometry.LocallyOfFiniteType D.aux_sym_535, D.auxDef_9185 h_step_32010 := by
  subst h_step_22825
  intro h_step_32010
  exact AuxNs1396.of_sheaf_list_lem_41 h_step_14244 S h_step_52900 h_step_52900.one_le_mult h_step_26621
    (schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary) hft L keep h_step_23407

private theorem of_sheaf_lem_3 (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (aux_sym_2105 B : AuxNs588.{u})
    (h_step_4023 : AuxNs6162 P 0 aux_sym_2105 B) (S : AuxNs6492.{u})
    [CharZero S.base] [AlgebraicGeometry.Smooth S.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535]
    (h_step_52900 : S.AuxNs91) (hP : P S.dim)
    (h_step_26621 : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hm1 : S.mult = 1) (H₁ H₂ : S.scheme.IdealSheafData) (aux_sym_7917 : S.boundary = [H₁])
    (hD : ∀ h_step_32010 : AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535, S.auxDef_9185 h_step_32010)
    (hV₂ : (S.aux_sym_5079 [H₂]).AuxNs91)
    (hH₁ : AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H₁)
    (hH₂ : AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H₂) :
    (aux_sym_2105 S).toAuxStruct71.AuxNs202 (aux_sym_2105 (S.aux_sym_5079 [H₂])).toAuxStruct71 := by
  have h_step_366 : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535],
      AuxNs5816 S.base S.aux_sym_535 S.ideal S.mult := by
    intro _i
    refine of_scheme_sheaf_lem_197 S.base S.aux_sym_535 S.ideal S.mult hm1 ?_
    intro x
    have hx := h_step_26621 x
    rw [hm1] at hx
    exact hx
  exact SchemeSheafNs30.of_sheaf_list_lem_39 aux_sym_7472 P hmono aux_sym_2105 B h_step_4023 S h_step_52900 hP h_step_26621 hD h_step_366
    [] H₁ H₂ aux_sym_7917 hV₂ (by intro _i; exact hH₁) (by intro _i; exact hH₂)

namespace AuxNs3509

private theorem scheme_lem_84 (h_step_14244 : AuxNs2545.{u})
    (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T)
    (aux_sym_7917 : T.boundary = []) (h_step_5457 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535],
      AuxNs4589 T.base T.aux_sym_535 T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).AuxNs91)
    (s : AuxNs3839 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
      (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
    (hs : s = schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
      (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      (s.proj s.length ≫ (auxDef_9862 T h.valid).aux_sym_535))
    (hVc : (sheafListDef_2 (auxDef_9862 T h.valid) s hft
      [AuxNs2495.sheafDef_29 s (sheafDef_10 T h.valid)]
      (auxDef_9862 T h.valid).boundary.length).AuxNs91)
    (aux_sym_1068 : (AuxStruct155.auxDef_8343 (A 0 (sheafListDef_2 (auxDef_9862 T h.valid) s hft
        [AuxNs2495.sheafDef_29 s (sheafDef_10 T h.valid)]
        (auxDef_9862 T h.valid).boundary.length)).toAuxStruct71).AuxNs5738
      (s.proj s.length ≫ (auxDef_9862 T h.valid).aux_sym_535) (s.ideal s.length)
      (auxDef_9862 T h.valid).mult (s.boundary s.length))
    (heq : auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)
      = s.auxDef_279 ((AuxStruct155.auxDef_8343 (A 0 (sheafListDef_2 (auxDef_9862 T h.valid) s hft
          [AuxNs2495.sheafDef_29 s (sheafDef_10 T h.valid)]
          (auxDef_9862 T h.valid).boundary.length)).toAuxStruct71).schemeSheafListDef_44
        (s.proj s.length ≫ (auxDef_9862 T h.valid).aux_sym_535) (s.ideal s.length)
        (auxDef_9862 T h.valid).mult (s.boundary s.length) aux_sym_1068) hinv) :
    AuxNs1146 (auxDef_11962 T h.valid)
      (auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)).auxDef_203
      (A 0 (T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e])).toAuxStruct71 := by
  have := h.valid.fld_2769
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  subst hs
  have := hft
  have h_step_19013 : (auxDef_9862 T h.valid).AuxNs91 :=
    AuxNs1715.aux_lem_16126 h_step_14244 P T h
  have h_step_21694 : AlgebraicGeometry.LocallyOfFiniteType (auxDef_9862 T h.valid).aux_sym_535 :=
    h_step_19013.fld_2769
  have h_step_23278 : AlgebraicGeometry.Smooth (auxDef_9862 T h.valid).aux_sym_535 := h_step_19013.smooth
  have h_step_28106 : CharZero (auxDef_9862 T h.valid).base := h_step_19013.charZero
  have h_step_39922 : CharZero
      ((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
        (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
        (auxDef_11962 T h.valid)).base := h.valid.charZero
  have h_step_29046 : AlgebraicGeometry.Smooth
      ((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
        (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
        (auxDef_11962 T h.valid)).aux_sym_535 := h_step_19013.smooth
  have h_step_36573 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
        (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
        (auxDef_11962 T h.valid)).aux_sym_535 := h_step_19013.fld_2769
  have h_step_8408 := AuxNs1715.aux_le_lem_4753 h_step_14244 P T h
  have aux_sym_4595 : AlgebraicGeometry.Smooth
      ((schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).proj
        (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).length ≫
        (auxDef_9862 T h.valid).aux_sym_535) :=
    AuxNs1715.aux_lem_25327 h_step_14244 (auxDef_9862 T h.valid) h_step_19013
      (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
        (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
      (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
        (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).length le_rfl
  have := aux_sym_4595
  have h_step_897 : auxDef_710 T h.valid = T.ideal :=
    eq_of_scheme_sheaf_lem_45 T.base T.aux_sym_535 T.ideal T.mult h_step_5457
  have h_step_6443 : (auxDef_9862 T h.valid).mult = 1 := by
    rw [aux_eq_lem_7430]
    show AuxNs6572.auxDef_11915 T.mult = 1
    rw [h_step_5457]
    exact aux_eq_lem_10377
  have h_step_23955 : (auxDef_9862 T h.valid).ideal = T.ideal.comap (auxDef_11962 T h.valid) := by
    rw [comap_eq_lem_29, h_step_897]
  have hqc : AlgebraicGeometry.QuasiCompact (auxDef_9862 T h.valid).aux_sym_535 :=
    h_step_19013.fld_16
  have hsurj : AlgebraicGeometry.Surjective (auxDef_11962 T h.valid) :=
    aux_sym_3461 T h.valid (h_step_14244.h_step_53125 T h.valid h.aux_sym_10154)
  have h_step_46575 : AlgebraicGeometry.LocallyOfFiniteType
      ((schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).proj
        (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).length ≫ T.aux_sym_535) := by
    have hx : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 :=
      h.valid.fld_2769
    rw [aux_eq_lem_7053 T]
    exact hx
  have h_step_30602 : AlgebraicGeometry.Smooth
      ((schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).proj
        (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).length ≫ T.aux_sym_535) := by
    have hx : AlgebraicGeometry.Smooth T.aux_sym_535 := h.valid.smooth
    rw [aux_eq_lem_7053 T]
    exact hx
  have h_step_14726 : List.drop 0
      ((schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).boundary
        (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).length) = [] :=
    (congrArg (List.drop 0)
        (eq_of_scheme_sheaf_lem_152 T.aux_sym_535 T.ideal T.mult T.boundary
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).length)).trans
      ((congrArg (List.drop 0) aux_sym_7917).trans rfl)
  have h_step_2727 : (sheafListDef_2 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) h_step_46575
      [AlgebraicGeometry.Scheme.Hom.ker e] 0).boundary
      = [AlgebraicGeometry.Scheme.Hom.ker e] := by
    rw [eq_of_sheaf_list_lem, h_step_14726]
    exact List.append_nil [AlgebraicGeometry.Scheme.Hom.ker e]
  have h_step_53627 : sheafListDef_2 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) h_step_46575
      [AlgebraicGeometry.Scheme.Hom.ker e] 0
      = T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e] :=
    of_scheme_sheaf_lem_40
      (eq_of_sheaf_list_lem_31 T h_step_46575 [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      (eq_of_sheaf_list_lem_8 T h.valid.charZero h_step_5457 h_step_46575 h_step_30602
        [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      ((eq_of_sheaf_list_lem_21 T h_step_5457 h_step_46575
        [AlgebraicGeometry.Scheme.Hom.ker e] 0).trans h_step_5457.symm)
      h_step_2727
  have h_step_24382 := of_sheaf_list_lem_5 h_step_14244 T h.valid h.aux_sym_10154 h_step_46575
    [AlgebraicGeometry.Scheme.Hom.ker e] 0
    (T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]) h_step_53627 hV
  have hpb := SchemeSheafNs30.of_scheme_lem_273 aux_sym_7472 P hmono (A 0) B (hspec 0)
    (T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]) hV h.fld_1950 h.aux_sym_10154 h_step_24382
    (Nat.succ_pos 0) (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
    (auxDef_11962 T h.valid) (aux_lem_16849 T h.valid) hqc
    (aux_eq_lem_633 T h.valid).symm (fun x _ => hsurj.1 x)
  have h_step_24312 : (sheafListDef_2 (auxDef_9862 T h.valid)
      (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
        (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (auxDef_11962 T h.valid)]
      (auxDef_9862 T h.valid).boundary.length).boundary
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (auxDef_11962 T h.valid)] :=
    eq_of_sheaf_list_lem_20 (auxDef_9862 T h.valid) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (auxDef_11962 T h.valid)]
  have h_step_48285 : sheafListDef_2 (auxDef_9862 T h.valid)
      (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
        (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (auxDef_11962 T h.valid)]
      (auxDef_9862 T h.valid).boundary.length
      = (T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
          (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
          (auxDef_11962 T h.valid) :=
    of_scheme_sheaf_lem_40
      (eq_of_sheaf_list_lem_31 (auxDef_9862 T h.valid) hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (auxDef_11962 T h.valid)]
        (auxDef_9862 T h.valid).boundary.length)
      ((eq_of_sheaf_list_lem_8 (auxDef_9862 T h.valid) h_step_28106 h_step_6443 hft aux_sym_4595
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (auxDef_11962 T h.valid)]
        (auxDef_9862 T h.valid).boundary.length).trans h_step_23955)
      ((eq_of_sheaf_list_lem_21 (auxDef_9862 T h.valid) h_step_6443 hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (auxDef_11962 T h.valid)]
        (auxDef_9862 T h.valid).boundary.length).trans h_step_5457.symm)
      h_step_24312
  have h_step_36136 := of_sheaf_list_lem_5 h_step_14244 (auxDef_9862 T h.valid) h_step_19013
    h_step_8408 hft
    [(AlgebraicGeometry.Scheme.Hom.ker e).comap (auxDef_11962 T h.valid)]
    (auxDef_9862 T h.valid).boundary.length
    ((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
      (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
      (auxDef_11962 T h.valid)) h_step_48285 hpb.1
  have h_step_55894 : (sheafListDef_2 (auxDef_9862 T h.valid)
      (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
        (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary) hft
      [AuxNs2495.sheafDef_29
        (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
        (sheafDef_10 T h.valid)]
      (auxDef_9862 T h.valid).boundary.length).boundary
      = [AuxNs2495.sheafDef_29
        (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
        (sheafDef_10 T h.valid)] :=
    eq_of_sheaf_list_lem_20 (auxDef_9862 T h.valid) hft
      [AuxNs2495.sheafDef_29
        (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
        (sheafDef_10 T h.valid)]
  have h_step_35581 : sheafListDef_2 (auxDef_9862 T h.valid)
      (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
        (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary) hft
      [AuxNs2495.sheafDef_29
        (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
        (sheafDef_10 T h.valid)]
      (auxDef_9862 T h.valid).boundary.length
      = ((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
          (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
          (auxDef_11962 T h.valid)).aux_sym_5079
        [AuxNs2495.sheafDef_29
          (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
            (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
          (sheafDef_10 T h.valid)] :=
    of_scheme_sheaf_lem_40
      (eq_of_sheaf_list_lem_31 (auxDef_9862 T h.valid) hft
        [AuxNs2495.sheafDef_29
          (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
            (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
          (sheafDef_10 T h.valid)]
        (auxDef_9862 T h.valid).boundary.length)
      ((eq_of_sheaf_list_lem_8 (auxDef_9862 T h.valid) h_step_28106 h_step_6443 hft aux_sym_4595
        [AuxNs2495.sheafDef_29
          (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
            (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
          (sheafDef_10 T h.valid)]
        (auxDef_9862 T h.valid).boundary.length).trans h_step_23955)
      ((eq_of_sheaf_list_lem_21 (auxDef_9862 T h.valid) h_step_6443 hft
        [AuxNs2495.sheafDef_29
          (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
            (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
          (sheafDef_10 T h.valid)]
        (auxDef_9862 T h.valid).boundary.length).trans h_step_5457.symm)
      h_step_55894
  have hV₂ : ((((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
        (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
        (auxDef_11962 T h.valid)).aux_sym_5079
      [AuxNs2495.sheafDef_29
        (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
        (sheafDef_10 T h.valid)])).AuxNs91 := by
    rw [← h_step_35581]
    exact hVc
  have hcmp : AlgebraicGeometry.LocallyOfFiniteType (auxDef_11962 T h.valid ≫ T.aux_sym_535) := by
    rw [← aux_eq_lem_633 T h.valid]
    exact h_step_21694
  have h_step_48662 : AuxNs4589 T.base T.aux_sym_535 T.ideal 1
      (AlgebraicGeometry.Scheme.Hom.ker e) := by
    have hx := hadm
    rw [h_step_5457] at hx
    exact hx
  have h_step_2030 := AuxNs4589.comap_of_scheme_sheaf_lem_51 T.aux_sym_535 h_step_48662
    (auxDef_11962 T h.valid) (SchemeSheafNs24.aux_lem_6591 T h.valid)
  have hA1 : ∀ m : ℕ, m = 1 →
      @AuxNs4589 T.base _ (auxDef_9862 T h.valid).scheme
        (auxDef_9862 T h.valid).aux_sym_535 h_step_21694
        (T.ideal.comap (auxDef_11962 T h.valid)) m
        ((AlgebraicGeometry.Scheme.Hom.ker e).comap (auxDef_11962 T h.valid)) := by
    rintro m rfl
    exact @of_scheme_sheaf_lem_118 T.base _ (auxDef_9862 T h.valid).scheme
      (auxDef_11962 T h.valid ≫ T.aux_sym_535) (auxDef_9862 T h.valid).aux_sym_535 hcmp h_step_21694
      (T.ideal.comap (auxDef_11962 T h.valid)) (T.ideal.comap (auxDef_11962 T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (auxDef_11962 T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (auxDef_11962 T h.valid)) 1
      (aux_eq_lem_633 T h.valid).symm rfl rfl h_step_2030
  have hbase := AuxNs1715.aux_lem_25670 h_step_14244 P T h
  have h_step_2283 : ∀ m : ℕ, (auxDef_9862 T h.valid).mult = m →
      AuxNs4589 (auxDef_9862 T h.valid).base
        ((schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
            (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).proj
          (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
            (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).length ≫
          (auxDef_9862 T h.valid).aux_sym_535)
        ((schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
            (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).ideal
          (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
            (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).length) m
        (AuxNs2495.sheafDef_29
          (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
            (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
          (sheafDef_10 T h.valid)) := by
    rintro m rfl
    exact of_sheaf_lem_21 h_step_14244 (auxDef_9862 T h.valid) h_step_19013 h_step_8408
      (sheafDef_10 T h.valid) hbase
      (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
        (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
      (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
        (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).length le_rfl
  have hA2 : ∀ m : ℕ, m = 1 →
      @AuxNs4589 T.base _ (auxDef_9862 T h.valid).scheme
        (auxDef_9862 T h.valid).aux_sym_535 h_step_21694
        (T.ideal.comap (auxDef_11962 T h.valid)) m
        (AuxNs2495.sheafDef_29
          (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
            (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
          (sheafDef_10 T h.valid)) := by
    rintro m rfl
    exact @of_scheme_sheaf_lem_118 T.base _ (auxDef_9862 T h.valid).scheme
      ((schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).proj
        (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).length ≫
        (auxDef_9862 T h.valid).aux_sym_535)
      (auxDef_9862 T h.valid).aux_sym_535 hft h_step_21694
      ((schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).ideal
        (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).length)
      (T.ideal.comap (auxDef_11962 T h.valid))
      (AuxNs2495.sheafDef_29
        (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
        (sheafDef_10 T h.valid))
      (AuxNs2495.sheafDef_29
        (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
        (sheafDef_10 T h.valid)) 1
      (aux_eq_lem_7053 (auxDef_9862 T h.valid))
      ((eq_of_scheme_sheaf_lem_127 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
        (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary
        (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).length).trans
        h_step_23955)
      rfl (h_step_2283 1 h_step_6443)
  have h_step_13957 : P ((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
      (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
      (auxDef_11962 T h.valid)).dim :=
    hmono _ _ (h_step_14244.aux_le_lem_6586 T h.valid) h.fld_1950
  have h_step_21574 : ∀ x : ↥(((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
      (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
      (auxDef_11962 T h.valid)).scheme),
      aux_sym_9990 (((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
        (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
        (auxDef_11962 T h.valid)).ideal) x ≤
      (((((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
        (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
        (auxDef_11962 T h.valid)).mult) : ℕ) : ℕ∞) := by
    intro x
    show aux_sym_9990 (T.ideal.comap (auxDef_11962 T h.valid)) x ≤ ((T.mult : ℕ) : ℕ∞)
    rw [aux_sym_7727 T.base T.aux_sym_535 (auxDef_11962 T h.valid) T.ideal x]
    exact h.aux_sym_10154 _
  have h_step_48390 : (((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
      (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
      (auxDef_11962 T h.valid)).mult) = 1 := h_step_5457
  have h_step_45311 : (((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
      (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
      (auxDef_11962 T h.valid)).boundary)
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (auxDef_11962 T h.valid)] := rfl
  have h_step_9925 := of_sheaf_lem_3 aux_sym_7472 P hmono (A 0) B (hspec 0)
    ((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
      (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535 (auxDef_11962 T h.valid))
    hpb.1 h_step_13957 h_step_21574 h_step_48390
    ((AlgebraicGeometry.Scheme.Hom.ker e).comap (auxDef_11962 T h.valid))
    (AuxNs2495.sheafDef_29
      (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
        (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
      (sheafDef_10 T h.valid))
    h_step_45311 h_step_36136 hV₂ (hA1 T.mult h_step_5457) (hA2 T.mult h_step_5457)
  have h_step_12015 : (auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)).auxDef_203.AuxNs202
      (A 0 (sheafListDef_2 (auxDef_9862 T h.valid)
        (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary) hft
        [AuxNs2495.sheafDef_29
          (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
            (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
          (sheafDef_10 T h.valid)]
        (auxDef_9862 T h.valid).boundary.length)).toAuxStruct71 := by
    rw [heq]
    refine AuxStruct71.AuxNs202.trans
      (of_scheme_sheaf_lem_156 (auxDef_9862 T h.valid).aux_sym_535
        (auxDef_9862 T h.valid).ideal (auxDef_9862 T h.valid).mult
        (auxDef_9862 T h.valid).boundary
        ((AuxStruct155.auxDef_8343 (A 0 (sheafListDef_2 (auxDef_9862 T h.valid)
            (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
              (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary) hft
            [AuxNs2495.sheafDef_29
              (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
                (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
              (sheafDef_10 T h.valid)]
            (auxDef_9862 T h.valid).boundary.length)).toAuxStruct71).schemeSheafListDef_44
          ((schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
              (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).proj
            (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
              (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).length ≫
            (auxDef_9862 T h.valid).aux_sym_535)
          ((schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
              (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).ideal
            (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
              (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).length)
          (auxDef_9862 T h.valid).mult
          ((schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
              (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).boundary
            (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
              (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary).length) aux_sym_1068)
        hinv) ?_
    exact AuxStruct155.of_scheme_lem_515 _
  have h_step_38204 : HEq ((A 0 (sheafListDef_2 (auxDef_9862 T h.valid)
        (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary) hft
        [AuxNs2495.sheafDef_29
          (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
            (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
          (sheafDef_10 T h.valid)]
        (auxDef_9862 T h.valid).boundary.length)).toAuxStruct71)
      ((A 0 (((T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).aux_sym_1880
          (auxDef_9862 T h.valid).scheme (auxDef_9862 T h.valid).aux_sym_535
          (auxDef_11962 T h.valid)).aux_sym_5079
        [AuxNs2495.sheafDef_29
          (schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
            (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary)
          (sheafDef_10 T h.valid)])).toAuxStruct71) := by
    rw [h_step_35581]
  have hcast := eq_of_heq h_step_38204
  rw [hcast] at h_step_12015
  exact hpb.2.of_scheme_lem_298 (h_step_9925.trans h_step_12015.symm)

theorem scheme_lem_5
    (h_step_14244 : AuxNs2545.{u}) (aux_sym_7472 : AuxNs6528.AuxNs1972.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T)
    (aux_sym_7917 : T.boundary = []) (h_step_5457 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535],
      AuxNs4589 T.base T.aux_sym_535 T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).AuxNs91) :
    AuxNs1146 (auxDef_11962 T h.valid)
      (auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)).auxDef_203
      (A 0 (T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e])).toAuxStruct71 := by
  have h_step_43592 : (auxDef_9862 T h.valid).boundary = [] :=
    (comap_eq_lem_49 T h.valid).trans
      ((congrArg
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (auxDef_11962 T h.valid)))
          aux_sym_7917).trans List.map_nil)
  have h_step_22006 : (auxDef_9862 T h.valid).boundary.length = 0 := congrArg List.length h_step_43592
  have hs : AuxNs1715.auxDef_4966 T h.valid hinv A
      = schemeSheafListDef_45 (auxDef_9862 T h.valid).aux_sym_535 (auxDef_9862 T h.valid).ideal
          (auxDef_9862 T h.valid).mult (auxDef_9862 T h.valid).boundary := by
    show AuxNs2495.auxDef_1477 hinv T (AuxNs2242.auxDef_658 A T)
        (auxDef_9862 T h.valid) ((auxDef_9862 T h.valid).boundary.length) = _
    rw [h_step_22006]
    exact aux_lem_2755 hinv T (AuxNs2242.auxDef_658 A T) _
  obtain ⟨hft, hVc, _, aux_sym_1068, heq, _⟩ :=
    AuxNs1715.aux_le_lem_5160 h_step_14244 hinv P hmono A B hspec T h
  exact scheme_lem_84 h_step_14244 aux_sym_7472 hinv P hmono A B hspec T h aux_sym_7917 h_step_5457
    e hadm hV (AuxNs1715.auxDef_4966 T h.valid hinv A) hs hft hVc aux_sym_1068 heq

theorem scheme_of_finset_lem
    (h_step_14244 : AuxNs2545.{u}) (aux_sym_7472 : AuxNs6528.AuxNs1972.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T)
    (aux_sym_7917 : T.boundary = []) (h_step_5457 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (h_step_206 : ∀ x : ↥T.scheme, x ∈ (AlgebraicGeometry.Scheme.Hom.ker e).support →
      ∃ (U : T.scheme.Opens) (n : ℕ) (c : AuxNs4495 T.aux_sym_535 U n) (j : Fin n),
        x ∈ U ∧ schemeSheafComapDef_13 (AlgebraicGeometry.Scheme.Hom.ker e) U =
          c.finsetDef_119 ({j} : Finset (Fin n)))
    (hle : AlgebraicGeometry.Scheme.Hom.ker e ≤ T.ideal)
    (hV : (T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).AuxNs91) :
    AuxNs1146 (auxDef_11962 T h.valid)
      (auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)).auxDef_203
      (A 0 (T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e])).toAuxStruct71 := by
  have := h.valid.fld_2769
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine scheme_lem_5 h_step_14244 aux_sym_7472 hinv P hmono A B hspec T h aux_sym_7917
    h_step_5457 e ?_ hV
  intro h_step_45255
  have : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := h_step_45255
  rw [h_step_5457]
  exact of_scheme_sheaf_lem_187 T.aux_sym_535 T.ideal
    (AlgebraicGeometry.Scheme.Hom.ker e) h_step_206 hle

theorem scheme_of_sheaf_lem_5
    (h_step_14244 : AuxNs2545.{u}) (aux_sym_7472 : AuxNs6528.AuxNs1972.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T)
    (aux_sym_7917 : T.boundary = []) (h_step_5457 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (aux_sym_2075 : schemeSheafDef_14 T.aux_sym_535 (AlgebraicGeometry.Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (aux_sym_5952 : T.ideal = schemeSheafDef_75 e J)
    (hV : (T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e]).AuxNs91) :
    AuxNs1146 (auxDef_11962 T h.valid)
      (auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)).auxDef_203
      (A 0 (T.aux_sym_5079 [AlgebraicGeometry.Scheme.Hom.ker e])).toAuxStruct71 := by
  have := h.valid.fld_2769
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine scheme_of_finset_lem h_step_14244 aux_sym_7472 hinv P hmono A B hspec T h aux_sym_7917 h_step_5457
    e ?_ ?_ hV
  · intro x hx
    exact finset_eq_of_scheme_sheaf_lem T.aux_sym_535
      (AlgebraicGeometry.Scheme.Hom.ker e) aux_sym_2075 x hx
  · rw [aux_sym_5952, eq_of_scheme_sheaf_lem_244]
    intro U
    exact AlgebraicGeometry.Scheme.Hom.le_ker_comp ..

end AuxNs3509

end AuxNs6572
