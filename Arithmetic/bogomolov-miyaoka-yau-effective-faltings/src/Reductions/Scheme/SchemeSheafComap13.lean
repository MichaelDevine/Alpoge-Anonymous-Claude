import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafComapIff2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace AuxNs6572

def AuxNs1155 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct71 X')
    (s : AuxStruct71 X) : Prop :=
  ∃ (r : ℕ → ℕ) (e : ∀ i, i ≤ s'.length → (s'.auxDef_136 i ≅ pullback φ (s.aux_sym_535 (r i)))),
    (∀ i < s'.length, r i < s.length) ∧
    (∀ i j : ℕ, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i < s.length, (¬ ∃ j < s'.length, r j = i) →
      ¬ ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.aux_sym_535 i))).support) ∧
    (∀ (i : ℕ) (hi : i ≤ s'.length),
      (e i hi).hom ≫ pullback.fst φ (s.aux_sym_535 (r i)) = s'.aux_sym_535 i) ∧
    (∀ (i : ℕ) (hi : i < s'.length) (hr : r i ≤ r (i + 1)),
      s'.aux_sym_1013 i ≫ (e i (Nat.le_of_lt hi)).hom =
        (e (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ s.schemeDef_5 φ hr) ∧
    (∀ (i : ℕ) (hi : i < s'.length),
      s'.center i =
        (s.center (r i)).comap
          ((e i (Nat.le_of_lt hi)).hom ≫ pullback.snd φ (s.aux_sym_535 (r i))))

private theorem iff_of_scheme_sheaf_lem_15 {X : Scheme.{u}} (I : X.IdealSheafData) :
    I ≠ ⊤ ↔ ∃ x, x ∈ I.support := by
  have hiff : I.support = ⊥ ↔ I = ⊤ := by simp
  constructor
  · intro aux_sym_8036
    by_contra hx
    refine aux_sym_8036 (hiff.mp (SetLike.ext fun y => ⟨fun hy => ?_, fun hy => (hy : False).elim⟩))
    exact absurd (⟨y, hy⟩ : ∃ x, x ∈ I.support) hx
  · rintro ⟨x, hx⟩ hI
    rw [hiff.mpr hI] at hx
    exact hx

private theorem comap_ne_of_scheme_sheaf_lem {X Y : Scheme.{u}} (E : X ≅ Y) (J : Y.IdealSheafData)
    (h : J ≠ ⊤) : J.comap E.hom ≠ ⊤ := by
  intro hc
  apply h
  have aux_sym_5952 : J = (J.comap E.hom).comap E.inv := by
    rw [← Scheme.IdealSheafData.comap_comp, E.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [aux_sym_5952, hc, Scheme.IdealSheafData.comap_top]

private theorem eq_of_scheme_lem_253 {A B C : Scheme.{u}} (u : A ⟶ B) {f g : B ⟶ C} (hfg : f = g)
    {k : A ⟶ C} (hk : u ≫ g = k) : u ≫ f = k := by
  rw [hfg]
  exact hk

private theorem eq_of_scheme_lem_66 {A B C D : Scheme.{u}} {u : A ⟶ B} {v : B ⟶ C} {w : A ⟶ C}
    (h : u ≫ v = w) (k : C ⟶ D) : u ≫ v ≫ k = w ≫ k := by
  rw [← Category.assoc, h]

private theorem comap_eq_of_scheme_sheaf_lem_124 {A B : Scheme.{u}} {u v : A ⟶ B} (h : u = v) (I : B.IdealSheafData) :
    I.comap u = I.comap v := by
  rw [h]

private theorem comap_eq_of_scheme_sheaf_lem_75 {A B : Scheme.{u}} (u : A ⟶ B) {I J : B.IdealSheafData}
    (h : I = J) : I.comap u = J.comap u := by
  rw [h]

private noncomputable def schemeDef_6 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ⟶ pullback φ g :=
  pullback.lift (pullback.fst φ f) (pullback.snd φ f ≫ θ.hom)
    (by rw [Category.assoc, hθ]; exact pullback.condition)

private theorem eq_of_scheme_lem_321 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    schemeDef_6 φ f g θ hθ ≫ pullback.fst φ g = pullback.fst φ f :=
  pullback.lift_fst _ _ _

private theorem eq_of_scheme_lem_309 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    schemeDef_6 φ f g θ hθ ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  pullback.lift_snd _ _ _

private noncomputable def schemeDef_213 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ≅ pullback φ g where
  hom := schemeDef_6 φ f g θ hθ
  inv := schemeDef_6 φ g f θ.symm (by rw [← hθ, Iso.symm_hom, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, eq_of_scheme_lem_321, eq_of_scheme_lem_321, Category.id_comp]
    · rw [Category.assoc, eq_of_scheme_lem_309, ← Category.assoc, eq_of_scheme_lem_309, Category.assoc, Iso.symm_hom,
        θ.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, eq_of_scheme_lem_321, eq_of_scheme_lem_321, Category.id_comp]
    · rw [Category.assoc, eq_of_scheme_lem_309, ← Category.assoc, eq_of_scheme_lem_309, Category.assoc, Iso.symm_hom,
        θ.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem eq_of_scheme_lem_457 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (schemeDef_213 φ f g θ hθ).hom ≫ pullback.fst φ g = pullback.fst φ f :=
  eq_of_scheme_lem_321 φ f g θ hθ

private theorem eq_of_scheme_lem_320 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (schemeDef_213 φ f g θ hθ).hom ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  eq_of_scheme_lem_309 φ f g θ hθ

private theorem eq_of_scheme_lem_22 {X X' A Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (u : A ≅ pullback φ f) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    ∃ v : A ≅ pullback φ g,
      v.hom ≫ pullback.fst φ g = u.hom ≫ pullback.fst φ f ∧
      v.hom ≫ pullback.snd φ g = u.hom ≫ pullback.snd φ f ≫ θ.hom := by
  refine ⟨u ≪≫ schemeDef_213 φ f g θ hθ, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, eq_of_scheme_lem_457]
  · rw [Iso.trans_hom, Category.assoc, eq_of_scheme_lem_320]

private theorem comap_iff_of_scheme_sheaf_lem_5 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X)
    (g : Z' ⟶ X) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) (I : Z.IdealSheafData)
    (J : Z'.IdealSheafData) (hIJ : J.comap θ.hom = I) :
    (I.comap (pullback.snd φ f) ≠ ⊤) ↔ (J.comap (pullback.snd φ g) ≠ ⊤) := by
  have h_step_2030 : (J.comap (pullback.snd φ g)).comap (schemeDef_213 φ f g θ hθ).hom
      = I.comap (pullback.snd φ f) := by
    rw [← Scheme.IdealSheafData.comap_comp, eq_of_scheme_lem_320, Scheme.IdealSheafData.comap_comp, hIJ]
  constructor
  · intro h hc
    apply h
    rw [← h_step_2030, hc, Scheme.IdealSheafData.comap_top]
  · intro h
    rw [← h_step_2030]
    exact comap_ne_of_scheme_sheaf_lem (schemeDef_213 φ f g θ hθ) _ h

private theorem comap_iff_of_scheme_lem {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : AuxStruct71 X)
    (i : ℕ) :
    ((s.center (s.auxDef_10513 i)).comap (pullback.snd φ (s.aux_sym_535 (s.auxDef_10513 i))) ≠ ⊤) ↔
      ((s.aux_decl_619.center i).comap (pullback.snd φ (s.aux_decl_619.aux_sym_535 i)) ≠ ⊤) :=
  comap_iff_of_scheme_sheaf_lem_5 φ (s.aux_sym_535 (s.auxDef_10513 i)) (s.aux_decl_619.aux_sym_535 i) (Iso.refl _)
    ((Category.id_comp (s.aux_decl_619.aux_sym_535 i)).trans (s.aux_eq_lem_16139 i))
    (s.center (s.auxDef_10513 i)) (s.aux_decl_619.center i) (Scheme.IdealSheafData.comap_id _)

private theorem eq_of_scheme_lem_147 {X : Scheme.{u}} (s : AuxStruct71 X) {a b : ℕ} (hab : a = b) :
    (eqToIso (congrArg s.auxDef_136 hab)).hom ≫ s.aux_sym_535 b = s.aux_sym_535 a := by
  subst hab
  simp

private theorem comap_eq_of_scheme_lem_28 {X : Scheme.{u}} (s : AuxStruct71 X) {a b : ℕ} (hab : a = b) :
    (s.center b).comap (eqToIso (congrArg s.auxDef_136 hab)).hom = s.center a := by
  subst hab
  simp

private theorem eq_of_scheme_lem_141 {X : Scheme.{u}} (s : AuxStruct71 X) {p q p' q' : ℕ}
    (hp : p = p') (hq : q = q') (hpq : p ≤ q) (hpq' : p' ≤ q') :
    s.aux_decl_44 hpq ≫ (eqToIso (congrArg s.auxDef_136 hp)).hom
      = (eqToIso (congrArg s.auxDef_136 hq)).hom ≫ s.aux_decl_44 hpq' := by
  subst hp
  subst hq
  simp

private theorem comap_ne_of_scheme_lem {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : AuxStruct71 X)
    {a b : ℕ} (hab : a = b)
    (h : (s.center b).comap (pullback.snd φ (s.aux_sym_535 b)) ≠ ⊤) :
    (s.center a).comap (pullback.snd φ (s.aux_sym_535 a)) ≠ ⊤ := by
  subst hab
  exact h

private theorem eq_of_scheme_lem_453 {X X' : Scheme.{u}} (s : AuxStruct71 X) (φ : X' ⟶ X) {i : ℕ}
    (h : i ≤ i) : s.schemeDef_5 φ h = 𝟙 (pullback φ (s.aux_sym_535 i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.eq_of_scheme_lem_6, Category.id_comp]
  · rw [s.eq_of_scheme_lem_5, s.aux_eq_lem_12019, Category.comp_id, Category.id_comp]

private theorem eq_of_scheme_lem_106 {X X' : Scheme.{u}} (s : AuxStruct71 X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    s.schemeDef_5 φ hbc ≫ s.schemeDef_5 φ hab = s.schemeDef_5 φ (hab.trans hbc) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.eq_of_scheme_lem_6, s.eq_of_scheme_lem_6, s.eq_of_scheme_lem_6]
  · rw [Category.assoc, s.eq_of_scheme_lem_5, ← Category.assoc, s.eq_of_scheme_lem_5, Category.assoc,
      s.aux_eq_lem_9867, s.eq_of_scheme_lem_5]

private theorem eq_of_scheme_lem_168 {X X' : Scheme.{u}} (s : AuxStruct71 X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) {W : Scheme.{u}}
    (k : pullback φ (s.aux_sym_535 a) ⟶ W) :
    s.schemeDef_5 φ hbc ≫ s.schemeDef_5 φ hab ≫ k
      = s.schemeDef_5 φ (hab.trans hbc) ≫ k := by
  rw [← Category.assoc, eq_of_scheme_lem_106]

private theorem eq_of_scheme_lem_348 {X X' : Scheme.{u}} (s : AuxStruct71 X) (φ : X' ⟶ X)
    {i i' : ℕ} (h : i ≤ i') {W : Scheme.{u}} (k : s.auxDef_136 i ⟶ W) :
    s.schemeDef_5 φ h ≫ pullback.snd φ (s.aux_sym_535 i) ≫ k
      = pullback.snd φ (s.aux_sym_535 i') ≫ s.aux_decl_44 h ≫ k := by
  rw [← Category.assoc, s.eq_of_scheme_lem_5, Category.assoc]

namespace AuxNs1155

theorem of_scheme_lem_252 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : AuxStruct71 X'}
    {s : AuxStruct71 X} (h : AuxNs1155 φ s' s) :
    AuxNs3978 φ s'.aux_decl_619 s.aux_decl_619 := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := h
  have hle : ∀ j : ℕ, j ≤ s'.aux_sym_10375 → s'.auxDef_10513 j ≤ s'.length := fun j hj =>
    s'.aux_le_lem_648 hj
  have h_step_5286 : ∀ i i' : ℕ, i ≤ i' → i' ≤ s'.length → r i ≤ r i' := by
    intro i i' hii hi'
    rcases eq_or_lt_of_le hii with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (h2 i i' hi' hlt)
  have h_step_7145 : ∀ (i i' : ℕ) (hii' : i ≤ i') (hi' : i' ≤ s'.length) {W : Scheme.{u}}
      (k : pullback φ (s.aux_sym_535 (r i)) ⟶ W),
      s'.aux_decl_44 hii' ≫ (e i (hii'.trans hi')).hom ≫ k
        = (e i' hi').hom ≫ s.schemeDef_5 φ (h_step_5286 i i' hii' hi') ≫ k := by
    intro i i' hii'
    induction i', hii' using Nat.le_induction with
    | base =>
      intro hi W k
      rw [s'.aux_eq_lem_12019, Category.id_comp, eq_of_scheme_lem_453, Category.id_comp]
    | succ m hm ih =>
      intro hi W k
      have hm' : m ≤ s'.length := le_trans (Nat.le_succ m) hi
      have h_step_52370 : m < s'.length := lt_of_lt_of_le (Nat.lt_succ_self m) hi
      have h_step_20229 : r m ≤ r (m + 1) := h_step_5286 m (m + 1) (Nat.le_succ m) hi
      have aux_sym_5024 : s'.aux_sym_1013 m ≫ (e m hm').hom
          = (e (m + 1) hi).hom ≫ s.schemeDef_5 φ h_step_20229 := aux_sym_10106 m h_step_52370 h_step_20229
      have h_step_31253 : s'.aux_decl_44 (hm.trans (Nat.le_succ m)) = s'.aux_sym_1013 m ≫ s'.aux_decl_44 hm := by
        rw [s'.aux_eq_lem_9810]
        exact (s'.aux_eq_lem_9867 hm (Nat.le_succ m)).symm
      rw [h_step_31253, Category.assoc, ih hm' k, ← Category.assoc, aux_sym_5024, Category.assoc,
        eq_of_scheme_lem_168]
  have key : ∀ j : ℕ, ∃ k : ℕ, j ≤ s'.aux_sym_10375 → s.auxDef_10513 k = r (s'.auxDef_10513 j) := by
    intro j
    rcases lt_trichotomy j s'.aux_sym_10375 with hj | hj | hj
    · have ha : s'.auxDef_10513 j < s'.length := s'.aux_lt_lem_726 hj
      have hc : s'.center (s'.auxDef_10513 j) ≠ ⊤ := s'.aux_ne_lem_16 hj
      have aux_sym_514 : s.center (r (s'.auxDef_10513 j)) ≠ ⊤ := by
        intro hcc
        apply hc
        rw [h7 (s'.auxDef_10513 j) ha, hcc, Scheme.IdealSheafData.comap_top]
      obtain ⟨k, _, aux_sym_969⟩ := s.aux_lt_lem_395 (h1 _ ha) aux_sym_514
      exact ⟨k, fun _ => aux_sym_969⟩
    · refine ⟨s.aux_sym_10375, fun _ => ?_⟩
      rw [s.aux_eq_lem_4846, hj, s'.aux_eq_lem_4846, h3]
    · exact ⟨0, fun hle' => absurd hle' (not_le.mpr hj)⟩
  choose μ hμ using key
  have hθ : ∀ (j : ℕ) (hj : j ≤ s'.aux_sym_10375),
      (eqToIso (congrArg s.auxDef_136 (hμ j hj).symm)).hom ≫ s.aux_decl_619.aux_sym_535 (μ j)
        = s.aux_sym_535 (r (s'.auxDef_10513 j)) := by
    intro j hj
    exact eq_of_scheme_lem_253 ((eqToIso (congrArg s.auxDef_136 (hμ j hj).symm)).hom)
      (s.aux_eq_lem_16139 (μ j)) (eq_of_scheme_lem_147 s (hμ j hj).symm)
  have h_step_9502 : ∀ (j : ℕ) (hj : j ≤ s'.aux_sym_10375),
      ∃ v : s'.aux_decl_619.auxDef_136 j ≅ pullback φ (s.aux_decl_619.aux_sym_535 (μ j)),
        v.hom ≫ pullback.fst φ (s.aux_decl_619.aux_sym_535 (μ j))
            = (e (s'.auxDef_10513 j) (hle j hj)).hom ≫
                pullback.fst φ (s.aux_sym_535 (r (s'.auxDef_10513 j))) ∧
        v.hom ≫ pullback.snd φ (s.aux_decl_619.aux_sym_535 (μ j))
            = (e (s'.auxDef_10513 j) (hle j hj)).hom ≫
                pullback.snd φ (s.aux_sym_535 (r (s'.auxDef_10513 j))) ≫
                  (eqToIso (congrArg s.auxDef_136 (hμ j hj).symm)).hom := by
    intro j hj
    exact eq_of_scheme_lem_22 φ (s.aux_sym_535 (r (s'.auxDef_10513 j))) (s.aux_decl_619.aux_sym_535 (μ j))
      (e (s'.auxDef_10513 j) (hle j hj)) (eqToIso (congrArg s.auxDef_136 (hμ j hj).symm)) (hθ j hj)
  choose E h_step_17907 h_step_14360 using h_step_9502
  have h_step_42717 : ∀ (j : ℕ) (hj : j ≤ s'.aux_sym_10375),
      (E j hj).hom ≫ pullback.fst φ (s.aux_decl_619.aux_sym_535 (μ j)) = s'.aux_decl_619.aux_sym_535 j := by
    intro j hj
    exact ((h_step_17907 j hj).trans (h5 (s'.auxDef_10513 j) (hle j hj))).trans
      (s'.aux_eq_lem_16139 j).symm
  unfold AuxNs3978
  refine ⟨μ, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hh := hμ j (le_of_lt hj)
    have hlt : s.auxDef_10513 (μ j) < s.auxDef_10513 s.aux_sym_10375 := by
      rw [hh, s.aux_eq_lem_4846]
      exact h1 (s'.auxDef_10513 j) (s'.aux_lt_lem_726 hj)
    exact s.aux_lem_11123.lt_iff_lt.mp hlt
  · intro j k hk hjk
    have hj1 : j ≤ s'.aux_sym_10375 := le_of_lt (lt_of_lt_of_le hjk hk)
    have hlt : s.auxDef_10513 (μ j) < s.auxDef_10513 (μ k) := by
      rw [hμ j hj1, hμ k hk]
      exact h2 (s'.auxDef_10513 j) (s'.auxDef_10513 k) (hle k hk) (s'.aux_lem_11123 hjk)
    exact s.aux_lem_11123.lt_iff_lt.mp hlt
  · have hh : s.auxDef_10513 (μ s'.aux_sym_10375) = s.auxDef_10513 s.aux_sym_10375 := by
      rw [hμ s'.aux_sym_10375 le_rfl, s'.aux_eq_lem_4846, h3, s.aux_eq_lem_4846]
    exact s.aux_lem_11123.injective hh
  · intro i hi
    have hi' : i < s.aux_sym_10375 := hi
    have h_step_52682 : s.auxDef_10513 i < s.length := s.aux_lt_lem_726 hi'
    constructor
    · intro hx
      have aux_sym_8036 : (s.center (s.auxDef_10513 i)).comap
          (pullback.snd φ (s.aux_sym_535 (s.auxDef_10513 i))) ≠ ⊤ :=
        (comap_iff_of_scheme_lem φ s i).mpr ((iff_of_scheme_sheaf_lem_15 _).mpr hx)
      obtain ⟨aux_sym_3336, hj0, h_step_36349⟩ : ∃ j < s'.length, r j = s.auxDef_10513 i := by
        by_contra hcon
        exact h4 (s.auxDef_10513 i) h_step_52682 hcon ((iff_of_scheme_sheaf_lem_15 _).mp aux_sym_8036)
      have hK : (s.center (r aux_sym_3336)).comap (pullback.snd φ (s.aux_sym_535 (r aux_sym_3336))) ≠ ⊤ :=
        comap_ne_of_scheme_lem φ s h_step_36349 aux_sym_8036
      have aux_sym_4296 : s'.center aux_sym_3336 ≠ ⊤ := by
        rw [h7 aux_sym_3336 hj0, Scheme.IdealSheafData.comap_comp]
        exact comap_ne_of_scheme_sheaf_lem (e aux_sym_3336 (le_of_lt hj0)) _ hK
      obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := s'.aux_lt_lem_395 hj0 aux_sym_4296
      refine ⟨k, aux_sym_6640, ?_⟩
      apply s.aux_lem_11123.injective
      rw [hμ k (le_of_lt aux_sym_6640), aux_sym_969]
      exact h_step_36349
    · rintro ⟨j, hj, rfl⟩
      refine (iff_of_scheme_sheaf_lem_15 _).mp ((comap_iff_of_scheme_lem φ s (μ j)).mp ?_)
      refine comap_ne_of_scheme_lem φ s (hμ j (le_of_lt hj)) ?_
      intro hcc
      refine s'.aux_ne_lem_16 hj ?_
      rw [h7 (s'.auxDef_10513 j) (s'.aux_lt_lem_726 hj), Scheme.IdealSheafData.comap_comp, hcc,
        Scheme.IdealSheafData.comap_top]
  · exact fun i hi => h_step_42717 i hi
  · intro j hj hr
    have hj1 : j ≤ s'.aux_sym_10375 := le_of_lt hj
    have hj2 : j + 1 ≤ s'.aux_sym_10375 := hj
    have h_step_32573 : s'.auxDef_10513 (j + 1) ≤ s'.length := hle (j + 1) hj2
    have aux_sym_5024 : s'.auxDef_10513 j ≤ s'.auxDef_10513 (j + 1) := le_of_lt (s'.aux_lt_lem_89 j)
    have h_step_12771 : r (s'.auxDef_10513 j) ≤ r (s'.auxDef_10513 (j + 1)) :=
      h_step_5286 (s'.auxDef_10513 j) (s'.auxDef_10513 (j + 1)) aux_sym_5024 h_step_32573
    refine pullback.hom_ext ?_ ?_
    · have hL : (s'.aux_decl_619.aux_sym_1013 j ≫ (E j hj1).hom)
          ≫ pullback.fst φ (s.aux_decl_619.aux_sym_535 (μ j)) = s'.aux_decl_619.aux_sym_535 (j + 1) := by
        rw [Category.assoc, h_step_42717 j hj1]
        exact (s'.aux_decl_619.aux_eq_lem_14680 j).symm
      have hR : ((E (j + 1) hj2).hom ≫ s.aux_decl_619.schemeDef_5 φ hr)
          ≫ pullback.fst φ (s.aux_decl_619.aux_sym_535 (μ j)) = s'.aux_decl_619.aux_sym_535 (j + 1) := by
        rw [Category.assoc, AuxStruct71.eq_of_scheme_lem_6, h_step_42717 (j + 1) hj2]
      exact hL.trans hR.symm
    · have hL := (Category.assoc (s'.aux_decl_619.aux_sym_1013 j) (E j hj1).hom
            (pullback.snd φ (s.aux_decl_619.aux_sym_535 (μ j)))).trans
          (((whisker_eq (s'.aux_decl_619.aux_sym_1013 j) (h_step_14360 j hj1)).trans
              (eq_whisker (s'.aux_eq_lem_6892 j) _)).trans
            ((h_step_7145 (s'.auxDef_10513 j) (s'.auxDef_10513 (j + 1)) aux_sym_5024 h_step_32573 _).trans
              ((whisker_eq _ (eq_of_scheme_lem_348 s φ h_step_12771 _)).trans
                (whisker_eq _ (whisker_eq _
                  (eq_of_scheme_lem_141 s (hμ j hj1).symm (hμ (j + 1) hj2).symm h_step_12771
                    (s.aux_mono_lem_88 hr)))))))
      have hR := (Category.assoc (E (j + 1) hj2).hom (s.aux_decl_619.schemeDef_5 φ hr)
            (pullback.snd φ (s.aux_decl_619.aux_sym_535 (μ j)))).trans
          ((whisker_eq (E (j + 1) hj2).hom
              (AuxStruct71.eq_of_scheme_lem_5 s.aux_decl_619 φ hr)).trans
            ((eq_of_scheme_lem_66 (h_step_14360 (j + 1) hj2) (s.aux_decl_619.aux_decl_44 hr)).trans
              ((Category.assoc _ _ _).trans
                ((whisker_eq _ (Category.assoc _ _ _)).trans
                  (whisker_eq _ (whisker_eq _
                    (whisker_eq _ (s.aux_eq_lem_8711 hr))))))))
      exact hL.trans hR.symm
  · intro j hj
    have hj1 : j ≤ s'.aux_sym_10375 := le_of_lt hj
    have haj : s'.auxDef_10513 j < s'.length := s'.aux_lt_lem_726 hj
    refine Eq.trans ?_ (comap_eq_of_scheme_sheaf_lem_124 (h_step_14360 j hj1) (s.center (s.auxDef_10513 (μ j)))).symm
    have hA := (comap_eq_of_scheme_lem_28 s (hμ j hj1).symm).symm
    have hB := comap_eq_of_scheme_sheaf_lem_75 (pullback.snd φ (s.aux_sym_535 (r (s'.auxDef_10513 j)))) hA
    have hC := comap_eq_of_scheme_sheaf_lem_75 (e (s'.auxDef_10513 j) (hle j hj1)).hom hB
    have hD : (s.center (r (s'.auxDef_10513 j))).comap
          ((e (s'.auxDef_10513 j) (hle j hj1)).hom ≫
            pullback.snd φ (s.aux_sym_535 (r (s'.auxDef_10513 j))))
        = ((s.center (r (s'.auxDef_10513 j))).comap
            (pullback.snd φ (s.aux_sym_535 (r (s'.auxDef_10513 j))))).comap
              (e (s'.auxDef_10513 j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have aux_sym_2947 : (s.center (s.auxDef_10513 (μ j))).comap
          ((e (s'.auxDef_10513 j) (hle j hj1)).hom ≫
            pullback.snd φ (s.aux_sym_535 (r (s'.auxDef_10513 j))) ≫
              (eqToIso (congrArg s.auxDef_136 (hμ j hj1).symm)).hom)
        = ((s.center (s.auxDef_10513 (μ j))).comap
            (pullback.snd φ (s.aux_sym_535 (r (s'.auxDef_10513 j))) ≫
              (eqToIso (congrArg s.auxDef_136 (hμ j hj1).symm)).hom)).comap
                (e (s'.auxDef_10513 j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have aux_sym_4641 : ((s.center (s.auxDef_10513 (μ j))).comap
          (pullback.snd φ (s.aux_sym_535 (r (s'.auxDef_10513 j))) ≫
            (eqToIso (congrArg s.auxDef_136 (hμ j hj1).symm)).hom)).comap
              (e (s'.auxDef_10513 j) (hle j hj1)).hom
        = (((s.center (s.auxDef_10513 (μ j))).comap
            (eqToIso (congrArg s.auxDef_136 (hμ j hj1).symm)).hom).comap
              (pullback.snd φ (s.aux_sym_535 (r (s'.auxDef_10513 j))))).comap
                (e (s'.auxDef_10513 j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    exact (((h7 (s'.auxDef_10513 j) haj).trans hD).trans hC).trans (aux_sym_2947.trans aux_sym_4641).symm

end AuxNs1155

namespace AuxNs3978

theorem of_scheme_lem_345 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : AuxStruct71 X'}
    {s : AuxStruct71 X} (h : AuxNs3978 φ s' s) :
    AuxNs1155 φ s' s := by
  unfold AuxNs3978 at h
  obtain ⟨r, e, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := h
  unfold AuxNs1155
  refine ⟨r, e, h1, h2, h3, ?_, h5, aux_sym_10106, h7⟩
  intro i hi hno hex
  exact hno ((h4 i hi).mp hex)

end AuxNs3978

end AuxNs6572
