import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafLinearMapMem
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafComapEq16
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafList55
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafList5
import Reductions.Scheme.SchemeSheafList
import Reductions.Scheme.SchemeSheafIdeal9
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafFinsetEq9
import Reductions.Scheme.SchemeSheafComap18
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def AuxNs4672.schemeSheafListDef_17 {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} (g : Y ⟶ X)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    {s₁ s₂ : AuxNs3839 q I' m' E'} {t₁ t₂ : AuxNs3839 p I m E}
    (hs : s₁ = s₂) (ht : t₁ = t₂)
    (c : AuxNs4672 g s₁.auxDef_2183.toAuxStruct71 t₁.auxDef_2183.toAuxStruct71) :
    AuxNs4672 g s₂.auxDef_2183.toAuxStruct71 t₂.auxDef_2183.toAuxStruct71 := by
  subst hs
  subst ht
  exact c

noncomputable abbrev AuxNs6492.schemeSheafListDef_8 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : AuxNs6492.{u} :=
  (T.aux_sym_4451 Y k' q g).aux_sym_5079 E'

private theorem of_scheme_sheaf_lem_70 {X : Scheme.{u}} (y : ↥X)
    (h : y ∈ (⊤ : X.IdealSheafData).support) : False := by
  have hb : (⊤ : X.IdealSheafData).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr rfl
  rw [hb] at h
  have h' : y ∈ ((⊥ : TopologicalSpace.Closeds ↥X) : Set ↥X) := h
  rw [TopologicalSpace.Closeds.coe_bot] at h'
  simp at h'

private theorem of_scheme_sheaf_lem_260 {A B : Scheme.{u}} (u : B ⟶ A)
    (I : A.IdealSheafData) (htop : I.comap u = ⊤) (y : ↥B) (hz : u.base y ∈ I.support) : False := by
  have hmem : y ∈ (I.comap u).support := Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr hz
  rw [htop] at hmem
  exact of_scheme_sheaf_lem_70 y hmem

private theorem of_scheme_lem_171 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Flat φ] {s' : AuxStruct71 X'} {s : AuxStruct71 X}
    (c : AuxNs4672 φ s' s) : AlgebraicGeometry.Flat c.auxDef_109 :=
  MorphismProperty.of_isPullback c.aux_lem_13384.flip inferInstance

private theorem le_of_scheme_sheaf_lem_22 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hX : AlgebraicGeometry.IsNoetherian X) (d : AuxNs3839 p I m E) :
    ∀ i ≤ d.length, AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have : AlgebraicGeometry.IsNoetherian X := hX
  intro i
  induction i with
  | zero =>
      intro _
      exact of_scheme_lem_251 d.toAuxStruct155.isoZero.symm
  | succ n ih =>
      intro hn
      have : AlgebraicGeometry.IsNoetherian (d.obj n) := ih (le_of_lt hn)
      exact of_scheme_sheaf_lem_34 (d.toAuxStruct155.fld_1324 n hn)

private theorem ne_of_scheme_sheaf_lem_3 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs3839 p I m E) (h : AuxNs3839.sheafComapDef_14 s) : s.sheafDef_28 ≠ ⊤ := h.1

private theorem aux_eq_zero_lem_2048 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u}) :
    (auxDef_1612 hinv T 0).length = 0 := eq_zero_of_scheme_sheaf_lem_2 _ _ _ _

private theorem nonempty_of_scheme_comap_lem_2 {A B : Scheme.{u}} (φ : B ⟶ A)
    (t : AuxStruct155 A) (t' : AuxStruct155 B) (ht : t.length = 1) (ht' : t'.length = 1)
    (ψ : t'.obj 0 ⟶ t.obj 0)
    (hψ : t'.isoZero.hom ≫ φ ≫ t.isoZero.inv = ψ) (aux_sym_10493 : AlgebraicGeometry.Flat ψ)
    (aux_sym_4296 : t'.center 0 = (t.center 0).comap ψ) (aux_sym_8036 : t'.center 0 ≠ ⊤) :
    Nonempty (AuxNs4672 φ t'.auxDef_203 t.auxDef_203) := by
  have := aux_sym_10493
  have hlt : (0 : ℕ) < t.length := by rw [ht]; omega
  have hlt' : (0 : ℕ) < t'.length := by rw [ht']; omega
  have hB : AuxNs5124 (t.map 0) (t.center 0) := t.fld_1324 0 hlt
  have hB' : AuxNs5124 (t'.map 0) ((t.center 0).comap ψ) := by
    have h := t'.fld_1324 0 hlt'
    rwa [aux_sym_4296] at h
  obtain ⟨qq, -, h_step_55426⟩ := hB.eq_of_scheme_sheaf_lem_219 ψ hB'
  refine ⟨AuxNs4672.schemeComapDef_7 φ t t' ht ht' qq ?_ ?_ aux_sym_8036⟩
  · rw [hψ]
    exact h_step_55426
  · rw [hψ]
    exact aux_sym_4296

private theorem nonempty_of_scheme_sheaf_lem_4 {k₁ k₂ : Type u}
    [Field k₁] [Field k₂] {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : SchemeSheafListStruct6.{u}) (S : AuxNs3839 p₁ I₁ m₁ E₁)
    (S' : AuxNs3839 p₂ I₂ m₂ E₂) (hS : AuxNs3839.sheafComapDef_14 S)
    (c : AuxNs4672 g S'.auxDef_203 S.auxDef_203)
    (htop : (S.sheafDef_28).comap c.auxDef_109 = ⊤) :
    Nonempty (AuxNs4672 g S'.auxDef_203 (AuxNs3839.auxDef_3552 hinv S).auxDef_203) := by
  have := hg
  have : AlgebraicGeometry.Flat c.auxDef_109 := of_scheme_lem_171 c
  have h_step_55447 : ∀ i : ℕ, i < (S.auxDef_12472 hS).toAuxStruct155.length →
      ∀ z : ↥((S.auxDef_12472 hS).toAuxStruct155.obj i),
        z ∈ ((S.auxDef_12472 hS).toAuxStruct155.center i).support →
        ∀ y : ↥(S'.obj S'.length),
          c.auxDef_109.base y ≠ ((S.auxDef_12472 hS).toAuxStruct155.proj i).base z := by
    intro i hi z hz y heq
    have hlen : (S.auxDef_12472 hS).toAuxStruct155.length = 1 :=
      AuxNs3839.aux_eq_lem_5620 ..
    have aux_sym_8999 : i = 0 := by omega
    subst aux_sym_8999
    have h_step_45611 : ((S.auxDef_12472 hS).toAuxStruct155.proj 0).base z ∈ S.sheafDef_28.support := hz
    have hz2 : c.auxDef_109.base y ∈ S.sheafDef_28.support := by
      rw [heq]
      exact h_step_45611
    exact of_scheme_sheaf_lem_260 c.auxDef_109 S.sheafDef_28 htop y hz2
  have h_step_4308 : (schemeSheafListDef_45 (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toAuxStruct155.length = 0 := eq_zero_of_scheme_sheaf_lem_2 _ _ _ _
  have e := AuxNs4672.schemeDef_273 c.auxDef_109 (S.auxDef_12472 hS).toAuxStruct155 h_step_55447
    (schemeSheafListDef_45 (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toAuxStruct155 h_step_4308
  have c2 := AuxNs4672.auxDef_279 S.toAuxStruct155 (S.auxDef_12472 hS).toAuxStruct155
    S'.toAuxStruct155
    (schemeSheafListDef_45 (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toAuxStruct155 c e
  refine ⟨?_⟩
  rw [AuxNs3839.aux_eq_lem_3911 hinv S hS, AuxNs3839.aux_eq_lem_3438]
  exact AuxNs4672.schemeDef_266 g S'.toAuxStruct155
    (S.auxDef_13977 (S.auxDef_12472 hS)).auxDef_203
    (schemeSheafListDef_45 (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toAuxStruct155 h_step_4308 c2

private theorem nonempty_of_scheme_sheaf_lem {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : SchemeSheafListStruct6.{u}) (S : AuxNs3839 p₁ I₁ m₁ E₁)
    (S' : AuxNs3839 p₂ I₂ m₂ E₂) (hS : AuxNs3839.sheafComapDef_14 S)
    (hS' : AuxNs3839.sheafComapDef_14 S') (c : AuxNs4672 g S'.auxDef_203 S.auxDef_203)
    (aux_sym_4296 : S'.sheafDef_28 = (S.sheafDef_28).comap c.auxDef_109) :
    Nonempty (AuxNs4672 g (AuxNs3839.auxDef_3552 hinv S').auxDef_203
      (AuxNs3839.auxDef_3552 hinv S).auxDef_203) := by
  have := hg
  have : AlgebraicGeometry.Flat c.auxDef_109 := of_scheme_lem_171 c
  have h1 : (S'.auxDef_12472 hS').toAuxStruct155.isoZero.hom ≫ c.auxDef_109 ≫
      (S.auxDef_12472 hS).toAuxStruct155.isoZero.inv
      = c.auxDef_109 ≫ (S.auxDef_12472 hS).toAuxStruct155.isoZero.inv :=
    Category.id_comp _
  have h2 : c.auxDef_109 ≫ (S.auxDef_12472 hS).toAuxStruct155.isoZero.inv = c.auxDef_109 :=
    Category.comp_id _
  have hconj : (S'.auxDef_12472 hS').toAuxStruct155.isoZero.hom ≫ c.auxDef_109 ≫
      (S.auxDef_12472 hS).toAuxStruct155.isoZero.inv = c.auxDef_109 := h1.trans h2
  obtain ⟨e⟩ := nonempty_of_scheme_comap_lem_2 c.auxDef_109
    (S.auxDef_12472 hS).toAuxStruct155
    (S'.auxDef_12472 hS').toAuxStruct155 (AuxNs3839.aux_eq_lem_5620 ..)
    (AuxNs3839.aux_eq_lem_5620 ..) c.auxDef_109 hconj
    (of_scheme_lem_171 c) aux_sym_4296 (ne_of_scheme_sheaf_lem_3 S' hS')
  refine ⟨?_⟩
  rw [AuxNs3839.aux_eq_lem_3911 hinv S hS,
    AuxNs3839.aux_eq_lem_3911 hinv S' hS',
    AuxNs3839.aux_eq_lem_3438, AuxNs3839.aux_eq_lem_3438]
  exact AuxNs4672.auxDef_279 S.toAuxStruct155 (S.auxDef_12472 hS).toAuxStruct155
    S'.toAuxStruct155 (S'.auxDef_12472 hS').toAuxStruct155 c e

private theorem comap_ne_zero_of_scheme_sheaf_lem (h_step_702 : AuxNs4130.{u})
    (aux_sym_6854 : AuxNs6492.{u})
    (h_step_8324 : Scheme.{u}) (k' : Type u) [h_step_13525 : Field k'] (aux_sym_9685 : h_step_8324 ⟶ Spec (CommRingCat.of k'))
    (φ : h_step_8324 ⟶ aux_sym_6854.scheme) (hφ : AlgebraicGeometry.Flat φ)
    (I' : h_step_8324.IdealSheafData) (E2 : List h_step_8324.IdealSheafData)
    (h_step_30236 : AuxNs982.AuxNs526 aux_sym_6854)
    (h_step_1243 : AuxNs982.AuxNs526 (@AuxNs6492.mk k' h_step_13525 h_step_8324 aux_sym_9685 I' aux_sym_6854.mult E2))
    (hI' : I' = aux_sym_6854.ideal.comap φ)
    (aux_sym_2947 : AuxNs6492.AuxNs1775 E2 (aux_sym_6854.boundary.map fun D => D.comap φ))
    (h_step_26827 : ∀ (A : aux_sym_6854.scheme.IdealSheafData) (y : ↥h_step_8324),
      aux_sym_9990 (A.comap φ) y = aux_sym_9990 A (φ y)) :
    (sheafFinsetListDef_4 I' aux_sym_6854.mult E2 ≠ 0 → sheafFinsetListDef_4 aux_sym_6854.ideal aux_sym_6854.mult aux_sym_6854.boundary ≠ 0) ∧
      (sheafFinsetListDef_4 aux_sym_6854.ideal aux_sym_6854.mult aux_sym_6854.boundary ≠ 0 →
        ((sheafListDef_13 aux_sym_6854.ideal aux_sym_6854.mult aux_sym_6854.boundary).comap φ = ⊤ ∨
          (sheafFinsetListDef_4 I' aux_sym_6854.mult E2 ≠ 0 ∧
            sheafListDef_13 I' aux_sym_6854.mult E2 = (sheafListDef_13 aux_sym_6854.ideal aux_sym_6854.mult aux_sym_6854.boundary).comap φ))) := by
  classical
  have := hφ
  subst hI'
  have h_step_22129 : (@AuxNs6492.mk k' h_step_13525 h_step_8324 aux_sym_9685 (aux_sym_6854.ideal.comap φ) aux_sym_6854.mult E2).aux_sym_5079
      (aux_sym_6854.boundary.map fun D => D.comap φ) = aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ :=
    AuxNs6492.aux_lem_77 h_step_8324 aux_sym_6854.mult rfl rfl rfl
  have h_step_44728 : AuxNs982.AuxNs526 (aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ) := by
    rw [← h_step_22129]
    exact AuxNs982.of_sheaf_list_lem h_step_702 _ h_step_1243 _ aux_sym_2947
  have hP : AuxNs982.AuxNs4614 aux_sym_6854 h_step_8324 k' aux_sym_9685 φ :=
    AuxNs982.AuxNs4614.of_scheme_sheaf_lem_4 h_step_702 aux_sym_6854 h_step_30236.valid h_step_8324 k' aux_sym_9685 φ h_step_44728.valid h_step_26827
  have aux_sym_2099 : sheafFinsetListDef_4 (aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ).ideal (aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ).mult
      (aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ).boundary = sheafFinsetListDef_4 (aux_sym_6854.ideal.comap φ) aux_sym_6854.mult E2 :=
    (AuxNs982.eq_of_scheme_sheaf_lem_255 (aux_sym_6854.ideal.comap φ) aux_sym_6854.mult aux_sym_2947).symm
  have h_step_41760 : sheafListDef_13 (aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ).ideal (aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ).mult
      (aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ).boundary = sheafListDef_13 (aux_sym_6854.ideal.comap φ) aux_sym_6854.mult E2 :=
    (AuxNs982.eq_of_scheme_sheaf_lem_48 (aux_sym_6854.ideal.comap φ) aux_sym_6854.mult aux_sym_2947).symm
  refine ⟨?_, ?_⟩
  · intro aux_sym_8036
    have hne' : sheafFinsetListDef_4 (aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ).ideal (aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ).mult
        (aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ).boundary ≠ 0 := by
      rw [aux_sym_2099]
      exact aux_sym_8036
    exact (AuxNs982.ne_zero_of_scheme_lem h_step_702 aux_sym_6854 h_step_8324 k' aux_sym_9685 φ h_step_30236 h_step_44728 hP hne').1
  · intro h0
    by_cases hz : sheafFinsetListDef_4 (aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ).ideal (aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ).mult
        (aux_sym_6854.aux_sym_4451 h_step_8324 k' aux_sym_9685 φ).boundary = 0
    · exact Or.inl (AuxNs982.comap_eq_of_scheme_lem h_step_702 aux_sym_6854 h_step_8324 k' aux_sym_9685 φ h_step_30236 h_step_44728 hP h0
        (Or.inl hz))
    · have hle := (AuxNs982.aux_sym_10240 h_step_702 aux_sym_6854 h_step_8324 k' aux_sym_9685 φ h_step_30236 h_step_44728
        hP).resolve_left hz
      rw [AuxNs982.aux_sym_1922] at hle
      rcases hle with hlt | ⟨hm, hx, hs⟩
      · exact Or.inl (AuxNs982.comap_eq_of_scheme_lem h_step_702 aux_sym_6854 h_step_8324 k' aux_sym_9685 φ h_step_30236 h_step_44728 hP h0
          (Or.inr hlt))
      · refine Or.inr ⟨?_, ?_⟩
        · rw [← aux_sym_2099]
          exact hz
        · rw [← h_step_41760]
          exact AuxNs982.comap_of_scheme_finset_lem_4 h_step_702 aux_sym_6854 h_step_8324 k' aux_sym_9685 φ h_step_30236 h_step_44728 hP
            hm.symm hx.symm
            (AuxNs982.finset_of_scheme_lem aux_sym_6854 h_step_8324 k' aux_sym_9685 φ hs)

private theorem aux_sym_1467
    (h_step_702 : AuxNs4130.{u}) (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : AuxNs982.AuxNs526 T)
    (hE : AuxNs6492.AuxNs1775 E' (T.boundary.map fun D => D.comap g))
    (hT' : AuxNs982.AuxNs526 (T.schemeSheafListDef_8 Y k' q g E'))
    (h_step_26621 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.aux_sym_535 = pB →
      ∀ (aux_sym_4484 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@AuxNs6492.mk T.base T.instField B pB aux_sym_4484 T.mult EB).AuxNs91 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), aux_sym_9990 (A.comap a) z = aux_sym_9990 A (a z))
    (S : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (S' : AuxNs3839 (T.schemeSheafListDef_8 Y k' q g E').aux_sym_535
      (T.schemeSheafListDef_8 Y k' q g E').ideal (T.schemeSheafListDef_8 Y k' q g E').mult
      (T.schemeSheafListDef_8 Y k' q g E').boundary)
    (h_step_30236 : AuxNs982.AuxNs526 (auxDef_2469 T S))
    (h_step_1243 : AuxNs982.AuxNs526
      (auxDef_2469 (T.schemeSheafListDef_8 Y k' q g E') S'))
    (c : AuxNs4672 g S'.auxDef_203 S.auxDef_203) :
    (AuxNs3839.sheafComapDef_14 S' →
        sheafFinsetListDef_4 (auxDef_2469 T S).ideal (auxDef_2469 T S).mult
          (auxDef_2469 T S).boundary ≠ 0) ∧
      (AuxNs3839.sheafComapDef_14 S →
        Nonempty (AuxNs4672 g S'.auxDef_203
            (AuxNs3839.auxDef_3552 hinv S).auxDef_203) ∨
          (AuxNs3839.sheafComapDef_14 S' ∧
            Nonempty (AuxNs4672 g
              (AuxNs3839.auxDef_3552 hinv S').auxDef_203
              (AuxNs3839.auxDef_3552 hinv S).auxDef_203))) := by
  classical
  have h_step_7483 : AlgebraicGeometry.Flat g := hg
  have h_step_10845 : @AlgebraicGeometry.Flat (T.schemeSheafListDef_8 Y k' q g E').scheme T.scheme g := hg
  have hflt : AlgebraicGeometry.Flat c.auxDef_109 := of_scheme_lem_171 c
  have hN : ∀ i : ℕ, i ≤ S.length → AlgebraicGeometry.IsNoetherian (S.obj i) :=
    le_of_scheme_sheaf_lem_22 hT.valid.aux_lem_606 S
  have hN' : ∀ i : ℕ, i ≤ S'.length → AlgebraicGeometry.IsNoetherian (S'.obj i) :=
    le_of_scheme_sheaf_lem_22 hT'.valid.aux_lem_606 S'
  obtain ⟨h_step_7204, h_step_46175⟩ := AuxNs4672.comap_eq_of_scheme_sheaf_lem_119 S S' c rfl hE hN hN'
  have hsq : IsPullback c.auxDef_109 (S'.proj S'.length) (S.proj S.length) g := by
    rw [AuxNs3839.aux_eq_lem_14248 S S.length,
      AuxNs3839.aux_eq_lem_14248 S' S'.length]
    exact c.aux_lem_13384
  have h_step_26827 : ∀ (A : (S.obj S.length).IdealSheafData) (y : ↥(S'.obj S'.length)),
      aux_sym_9990 (A.comap c.auxDef_109) y = aux_sym_9990 A (c.auxDef_109 y) :=
    fun A y => h_step_26621 (S.obj S.length) (S.proj S.length) (S.proj S.length ≫ T.aux_sym_535) rfl
      (S.ideal S.length) (S.boundary S.length) h_step_30236.valid (S'.obj S'.length) c.auxDef_109
      (S'.proj S'.length) hsq A y
  have h_step_20283 := comap_ne_zero_of_scheme_sheaf_lem h_step_702 (auxDef_2469 T S)
    (S'.obj S'.length) k' (S'.proj S'.length ≫ q) c.auxDef_109
    (of_scheme_lem_171 c) (S'.ideal S'.length) (S'.boundary S'.length)
    h_step_30236 h_step_1243 h_step_7204 h_step_46175 h_step_26827
  refine ⟨fun h_step_28227 => h_step_20283.1
    (aux_ne_zero_lem_381 (T.schemeSheafListDef_8 Y k' q g E') S' h_step_28227), ?_⟩
  intro h_step_6258
  have h0 := aux_ne_zero_lem_381 T S h_step_6258
  rcases h_step_20283.2 h0 with h_step_55447 | ⟨hne', h_step_46929⟩
  · exact Or.inl
      (nonempty_of_scheme_sheaf_lem_4 g hg hinv S S' h_step_6258 c h_step_55447)
  · have h_step_28227 : AuxNs3839.sheafComapDef_14 S' :=
      aux_lem_7326 h_step_702 (T.schemeSheafListDef_8 Y k' q g E') S'
        h_step_1243 hne'
    exact Or.inr ⟨h_step_28227, nonempty_of_scheme_sheaf_lem g hg hinv S S' h_step_6258 h_step_28227 c h_step_46929⟩

private theorem le_of_scheme_sheaf_lem_7
    (h_step_702 : AuxNs4130.{u}) (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : AuxNs982.AuxNs526 T)
    (hE : AuxNs6492.AuxNs1775 E' (T.boundary.map fun D => D.comap g))
    (hT' : AuxNs982.AuxNs526 (T.schemeSheafListDef_8 Y k' q g E'))
    (h_step_26621 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.aux_sym_535 = pB →
      ∀ (aux_sym_4484 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@AuxNs6492.mk T.base T.instField B pB aux_sym_4484 T.mult EB).AuxNs91 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), aux_sym_9990 (A.comap a) z = aux_sym_9990 A (a z))
    (n : ℕ) :
    n ≤ auxDef_13407 hinv T →
    ∃ j : ℕ,
      (∀ j' : ℕ, j' < j →
        AuxNs3839.sheafComapDef_14 (auxDef_1612 hinv (T.schemeSheafListDef_8 Y k' q g E') j')) ∧
      Nonempty (AuxNs4672 g
        (auxDef_1612 hinv (T.schemeSheafListDef_8 Y k' q g E') j).auxDef_203
        (auxDef_1612 hinv T n).auxDef_203) := by
  have := hg
  induction n with
  | zero =>
    intro _
    refine ⟨0, fun j' hj' => absurd hj' (Nat.not_lt_zero j'), ⟨?_⟩⟩
    refine AuxNs4672.schemeDef_273 g (auxDef_1612 hinv T 0).toAuxStruct155 ?_
      (auxDef_1612 hinv (T.schemeSheafListDef_8 Y k' q g E') 0).toAuxStruct155
      (aux_eq_zero_lem_2048 hinv (T.schemeSheafListDef_8 Y k' q g E'))
    intro i hi
    exact absurd hi (by rw [aux_eq_zero_lem_2048 hinv T]; exact Nat.not_lt_zero i)
  | succ n ih =>
    intro hn
    have hn' : n < auxDef_13407 hinv T := lt_of_lt_of_le (Nat.lt_succ_self n) hn
    obtain ⟨j, h_step_36480, hc⟩ := ih (le_of_lt hn')
    obtain ⟨c⟩ := hc
    have h_step_6258 : AuxNs3839.sheafComapDef_14 (auxDef_1612 hinv T n) :=
      of_scheme_sheaf_lem_165 hinv T.aux_sym_535 T.ideal T.mult T.boundary n hn'
    rcases (aux_sym_1467 h_step_702 hinv T Y k' q g hg E' hT hE hT' h_step_26621
      (auxDef_1612 hinv T n)
      (auxDef_1612 hinv (T.schemeSheafListDef_8 Y k' q g E') j)
      (aux_lem_12462 h_step_702 hinv T hT n)
      (aux_lem_12462 h_step_702 hinv
        (T.schemeSheafListDef_8 Y k' q g E') hT' j) c).2 h_step_6258 with h | ⟨h_step_28227, h⟩
    · exact ⟨j, h_step_36480, h⟩
    · refine ⟨j + 1, ?_, h⟩
      intro j' hj'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with h1 | h1
      · exact h_step_36480 j' h1
      · rw [h1]
        exact h_step_28227

theorem of_scheme_sheaf_lem_12
    (h_step_702 : AuxNs4130.{u}) (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (E' : List Y.IdealSheafData)
    (hT : AuxNs982.AuxNs526 T)
    (hE : AuxNs6492.AuxNs1775 E' (T.boundary.map fun D => D.comap g))
    (hT' : AuxNs982.AuxNs526 (T.schemeSheafListDef_8 Y k' q g E'))
    (h_step_26621 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.aux_sym_535 = pB →
      ∀ (aux_sym_4484 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@AuxNs6492.mk T.base T.instField B pB aux_sym_4484 T.mult EB).AuxNs91 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), aux_sym_9990 (A.comap a) z = aux_sym_9990 A (a z)) :
    AuxNs3978 g
      (auxDef_8669 hinv (T.schemeSheafListDef_8 Y k' q g E')).toAuxStruct71
      (auxDef_8669 hinv T).toAuxStruct71 := by
  classical
  have hg : AlgebraicGeometry.Flat g := inferInstance
  obtain ⟨j, h_step_36480, hc⟩ := le_of_scheme_sheaf_lem_7 h_step_702 hinv T Y k' q g hg E'
    hT hE hT' h_step_26621 (auxDef_13407 hinv T) le_rfl
  obtain ⟨c⟩ := hc
  have h_step_15684 : ¬ AuxNs3839.sheafComapDef_14
      (auxDef_1612 hinv (T.schemeSheafListDef_8 Y k' q g E') j) := by
    intro h_step_28227
    refine (aux_sym_1467 h_step_702 hinv T Y k' q g hg E' hT hE hT' h_step_26621
      (auxDef_1612 hinv T (auxDef_13407 hinv T))
      (auxDef_1612 hinv (T.schemeSheafListDef_8 Y k' q g E') j)
      (aux_lem_12462 h_step_702 hinv T hT
        (auxDef_13407 hinv T))
      (aux_lem_12462 h_step_702 hinv
        (T.schemeSheafListDef_8 Y k' q g E') hT' j) c).1 h_step_28227 ?_
    exact aux_eq_zero_lem_1693 h_step_702 hinv T hT
  have h_step_48016 : schemeSheafListDef_33 hinv (T.schemeSheafListDef_8 Y k' q g E').aux_sym_535
      (T.schemeSheafListDef_8 Y k' q g E').ideal (T.schemeSheafListDef_8 Y k' q g E').mult
      (T.schemeSheafListDef_8 Y k' q g E').boundary = j :=
    eq_of_scheme_sheaf_lem_103 hinv (T.schemeSheafListDef_8 Y k' q g E').aux_sym_535
      (T.schemeSheafListDef_8 Y k' q g E').ideal (T.schemeSheafListDef_8 Y k' q g E').mult
      (T.schemeSheafListDef_8 Y k' q g E').boundary j
      ((AuxNs3839.aux_iff_lem_380 hinv
        (schemeSheafListDef_45 (T.schemeSheafListDef_8 Y k' q g E').aux_sym_535
          (T.schemeSheafListDef_8 Y k' q g E').ideal (T.schemeSheafListDef_8 Y k' q g E').mult
          (T.schemeSheafListDef_8 Y k' q g E').boundary) j).mpr h_step_15684) h_step_36480
  rw [aux_lem_6215, aux_lem_6215, of_scheme_sheaf_lem_280,
    of_scheme_sheaf_lem_280, h_step_48016]
  exact AuxNs4672.aux_lem_1567 c

private theorem of_scheme_lem_85 {X Y B Q : Scheme.{u}} {hm : Y ⟶ X}
    [AlgebraicGeometry.Smooth hm] {b : B ⟶ X} {a : Q ⟶ B} {b' : Q ⟶ Y}
    (hsq : IsPullback a b' b hm) : AlgebraicGeometry.Smooth a :=
  MorphismProperty.of_isPullback hsq.flip inferInstance

theorem of_scheme_sheaf_lem_46
    (h_step_702 : AuxNs4130.{u}) (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (hT : AuxNs982.AuxNs526 T)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (_hq : h ≫ T.aux_sym_535 = q) (E' : List Y.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E')
    (hT' : AuxNs982.AuxNs526 ((T.aux_sym_1880 Y q h).aux_sym_5079 E')) :
    AuxNs3978 h
      (auxDef_8669 hinv ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71
      (auxDef_8669 hinv T).toAuxStruct71 := by
  have : AlgebraicGeometry.Flat h := inferInstance
  have aux_sym_2947 : AuxNs6492.AuxNs1775 E' (T.boundary.map fun D => D.comap h) := hE.symm
  have aux_sym_10464 : AuxNs982.AuxNs526 (T.schemeSheafListDef_8 Y T.base q h E') := hT'
  have h_step_26621 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.aux_sym_535 = pB →
      ∀ (aux_sym_4484 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@AuxNs6492.mk T.base T.instField B pB aux_sym_4484 T.mult EB).AuxNs91 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b h →
          ∀ (A : B.IdealSheafData) (z : ↥Q), aux_sym_9990 (A.comap a) z = aux_sym_9990 A (a z) := by
    intro B b pB aux_sym_6233 aux_sym_4484 EB hvalid Q a b' hsq A z
    have : CharZero T.base := hvalid.charZero
    have : AlgebraicGeometry.Smooth pB := hvalid.smooth
    have : AlgebraicGeometry.Smooth a := of_scheme_lem_85 hsq
    exact aux_sym_7727 T.base pB a A z
  exact of_scheme_sheaf_lem_12 h_step_702 hinv T Y T.base q h E' hT aux_sym_2947 aux_sym_10464 h_step_26621

end AuxNs6572

end
