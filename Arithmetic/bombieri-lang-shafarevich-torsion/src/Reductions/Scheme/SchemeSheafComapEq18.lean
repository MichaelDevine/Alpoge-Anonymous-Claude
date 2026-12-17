import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeSheafComapLe5
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem sheaf_eq_of_scheme_lem_10 {S X : Scheme.{u}} (σ : S ⟶ X) :
    schemeSheafDef_75 σ (⊤ : S.IdealSheafData) = ⊤ := by
  have hemp : IsEmpty ↥(⊤ : S.IdealSheafData).subscheme := inferInstance
  have hqc : QuasiCompact ((⊤ : S.IdealSheafData).subschemeι ≫ σ) := by
    constructor
    intro U _ _
    convert isCompact_empty
    exact Set.eq_empty_of_isEmpty _
  rw [eq_of_scheme_sheaf_lem_244, ← Scheme.IdealSheafData.support_eq_bot_iff]
  have hs := Scheme.Hom.support_ker ((⊤ : S.IdealSheafData).subschemeι ≫ σ)
  rw [Set.range_eq_empty, closure_empty] at hs
  refine SetLike.coe_injective ?_
  rw [hs]
  simp

private theorem iff_of_scheme_sheaf_lem_16 {S X : Scheme.{u}} (σ : S ⟶ X) [IsClosedImmersion σ]
    (I : S.IdealSheafData) : schemeSheafDef_75 σ I = ⊤ ↔ I = ⊤ := by
  constructor
  · intro hI
    have h2 : (schemeSheafDef_75 σ I).comap σ = I := comap_eq_of_scheme_sheaf_lem_69 σ I
    rw [hI] at h2
    rw [← h2]
    simp
  · rintro rfl
    exact sheaf_eq_of_scheme_lem_10 σ

private theorem eq_of_scheme_lem_383 {Sc : Scheme.{u}} (t : AuxStruct71 Sc) {a a' : ℕ} (ha : a = a') :
    eqToHom (congrArg t.auxDef_136 ha) ≫ t.aux_sym_535 a' = t.aux_sym_535 a := by
  subst ha
  simp

private theorem eq_of_scheme_lem_73 {Sc A C : Scheme.{u}} (t : AuxStruct71 Sc) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.auxDef_136 b) (f : A ⟶ t.auxDef_136 a) (u : C ⟶ A)
    (H : g ≫ t.aux_decl_44 hab = u ≫ f) :
    (g ≫ eqToHom (congrArg t.auxDef_136 hb)) ≫ t.aux_decl_44 hab'
      = u ≫ (f ≫ eqToHom (congrArg t.auxDef_136 ha)) := by
  subst ha
  subst hb
  simpa using H

private theorem of_scheme_lem_350 {Sc A : Scheme.{u}} (t : AuxStruct71 Sc) {a a' : ℕ}
    (ha : a = a') (f : A ⟶ t.auxDef_136 a) (hf : IsClosedImmersion f) :
    IsClosedImmersion (f ≫ eqToHom (congrArg t.auxDef_136 ha)) := by
  subst ha
  simpa using hf

private theorem eq_of_scheme_sheaf_lem_295 {Sc A : Scheme.{u}} (t : AuxStruct71 Sc)
    (I : A.IdealSheafData) {a a' : ℕ} (ha : a = a') (f : A ⟶ t.auxDef_136 a)
    (hf : t.center a = schemeSheafDef_75 f I) :
    t.center a' = schemeSheafDef_75 (f ≫ eqToHom (congrArg t.auxDef_136 ha)) I := by
  subst ha
  simpa using hf

private theorem eq_of_scheme_lem_356 {Sc A C : Scheme.{u}} (t : AuxStruct71 Sc)
    {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.auxDef_136 b) (f : A ⟶ t.auxDef_136 a)
    (H : g.ker = schemeSheafDef_9 (t.aux_decl_44 hab) (t.center a) f.ker) :
    (g ≫ eqToHom (congrArg t.auxDef_136 hb)).ker
      = schemeSheafDef_9 (t.aux_decl_44 hab') (t.center a') (f ≫ eqToHom (congrArg t.auxDef_136 ha)).ker := by
  subst ha
  subst hb
  simpa using H

theorem of_scheme_lem_339 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : AuxStruct71 S) (t : AuxStruct71 X)
    (hN : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.auxDef_136 i))
    (h : AuxNs6746 j B t) :
    AuxNs6746 j B.aux_decl_619 t.aux_decl_619 := by
  obtain ⟨hlen, σ, hci, h0, hsq, aux_sym_4296, aux_sym_5181⟩ := h
  have aux_sym_8846 : ∀ i : ℕ, i < B.length → (B.center i = ⊤ ↔ t.center i = ⊤) := by
    intro i hi
    have := hci i hi.le
    rw [aux_sym_4296 i hi]
    exact (iff_of_scheme_sheaf_lem_16 (σ i hi.le) (B.center i)).symm
  have h_step_35155 : B.auxDef_10513 = t.auxDef_10513 :=
    AuxStruct71.aux_eq_lem_11905 B t hlen aux_sym_8846
  have h_step_822 : B.aux_sym_10375 = t.aux_sym_10375 :=
    AuxStruct71.aux_eq_lem_13307 B t hlen aux_sym_8846
  have h_step_33586 : ∀ i : ℕ, B.auxDef_10513 i = t.auxDef_10513 i := fun i => congrFun h_step_35155 i
  have h_step_7145 : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ B.length),
      σ b hb ≫ t.aux_decl_44 hab = B.aux_decl_44 hab ≫ σ a (le_trans hab hb) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
        intro hb
        rw [t.aux_eq_lem_12019, B.aux_eq_lem_12019, Category.comp_id, Category.id_comp]
    | succ b hab ih =>
        intro hb
        have hbl : b < B.length := hb
        have e1 : t.aux_sym_1013 b ≫ t.aux_decl_44 hab = t.aux_decl_44 (le_trans hab (Nat.le_succ b)) := by
          rw [AuxStruct71.aux_eq_lem_9810]
          exact t.aux_eq_lem_9867 hab (Nat.le_succ b)
        have e2 : B.aux_sym_1013 b ≫ B.aux_decl_44 hab = B.aux_decl_44 (le_trans hab (Nat.le_succ b)) := by
          rw [AuxStruct71.aux_eq_lem_9810]
          exact B.aux_eq_lem_9867 hab (Nat.le_succ b)
        rw [← e1, ← Category.assoc, hsq b hbl, Category.assoc, ih hbl.le, ← Category.assoc, e2]
  have h_step_9727 : ∀ (i : ℕ) (hi : i ≤ B.length),
      σ i hi ≫ t.aux_sym_535 i = B.aux_sym_535 i ≫ j := by
    intro i hi
    have hd := h_step_7145 0 i (Nat.zero_le i) hi
    rw [AuxStruct71.aux_eq_lem_8889, AuxStruct71.aux_eq_lem_8889, ← Category.assoc (σ i hi), hd]
    simp only [Category.assoc, h0]
  have key : ∀ (a c : ℕ) (hac : a + 1 ≤ c), (∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤) →
      ∀ (hc : c ≤ B.length) (ha : a < B.length),
      (σ c hc).ker
        = schemeSheafDef_9 (t.aux_decl_44 (Nat.le_of_succ_le hac)) (t.center a) (σ a ha.le).ker := by
    intro a c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ hc ha
        have hk := aux_sym_5181 a ha
        rw [AuxStruct71.aux_eq_lem_9810] at hk
        exact hk
    | succ c hac ih =>
        intro htop hc ha
        have aux_sym_446 : c < B.length := hc
        have hc' : c ≤ B.length := le_of_lt aux_sym_446
        have h_step_30806 : ∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤ :=
          fun d aux_sym_1538 aux_sym_5488 => htop d aux_sym_1538 (Nat.lt_succ_of_lt aux_sym_5488)
        have h_step_4072 : t.center c = ⊤ := htop c hac (Nat.lt_succ_self c)
        have : IsLocallyNoetherian (t.auxDef_136 c) := hN c (by omega)
        have : IsLocallyNoetherian (t.auxDef_136 (c + 1)) := hN (c + 1) (by omega)
        have h_step_33523 := ih h_step_30806 hc' ha
        have hk := aux_sym_5181 c aux_sym_446
        rw [h_step_4072, comap_eq_of_scheme_sheaf_lem_33 (t.aux_sym_1013 c) ((σ c aux_sym_446.le).ker), h_step_33523] at hk
        have hiso : IsIso (t.aux_sym_1013 c) := by
          have hB := t.aux_lem_28122 c (by omega)
          rw [h_step_4072] at hB
          exact hB.of_scheme_sheaf_lem_145
        have hbl : AuxNs5124 (t.aux_decl_44 (Nat.le_of_succ_le hac)) (t.center a) := by
          have : IsIso (t.aux_decl_44 hac) := t.aux_lem_18436 hac (by omega) h_step_30806
          have hB : AuxNs5124 (t.aux_sym_1013 a) (t.center a) := t.aux_lem_28122 a (by omega)
          have hcomp := hB.of_scheme_lem_190 (asIso (t.aux_decl_44 hac))
          have heq2 : (asIso (t.aux_decl_44 hac)).hom ≫ t.aux_sym_1013 a
              = t.aux_decl_44 (Nat.le_of_succ_le hac) := by
            rw [AuxStruct71.aux_eq_lem_9810]
            exact t.aux_eq_lem_9867 (Nat.le_succ a) hac
          rw [heq2] at hcomp
          exact hcomp
        have heq : t.aux_sym_1013 c ≫ t.aux_decl_44 (Nat.le_of_succ_le hac)
            = t.aux_decl_44 (Nat.le_of_succ_le (le_trans hac (Nat.le_succ c))) := by
          rw [AuxStruct71.aux_eq_lem_9810]
          exact t.aux_eq_lem_9867 (Nat.le_of_succ_le hac) (Nat.le_succ c)
        rw [hk, ← comap_eq_of_scheme_sheaf_lem_139 (t.aux_sym_1013 c) (t.aux_decl_44 (Nat.le_of_succ_le hac))
          (t.center a) ((σ a ha.le).ker) hbl, heq]
  have h1 : ∀ (i : ℕ) (hi : i ≤ B.aux_sym_10375),
      IsClosedImmersion (σ (B.auxDef_10513 i) (B.aux_le_lem_648 hi) ≫
        eqToHom (congrArg t.auxDef_136 (h_step_33586 i))) := by
    intro i hi
    exact of_scheme_lem_350 t (h_step_33586 i) _ (hci _ _)
  have h2 : (σ (B.auxDef_10513 0) (B.aux_le_lem_648 (Nat.zero_le B.aux_sym_10375)) ≫
      eqToHom (congrArg t.auxDef_136 (h_step_33586 0))) ≫ t.aux_decl_619.isoZero.hom
      = B.aux_decl_619.isoZero.hom ≫ j := by
    simp only [AuxStruct71.aux_eq_lem_8273, AuxStruct71.aux_eq_lem_2837]
    rw [Category.assoc, eq_of_scheme_lem_383 t (h_step_33586 0)]
    exact h_step_9727 (B.auxDef_10513 0) (B.aux_le_lem_648 (Nat.zero_le B.aux_sym_10375))
  have h3 : ∀ (i : ℕ) (hi : i < B.aux_sym_10375),
      (σ (B.auxDef_10513 (i + 1)) (B.aux_le_lem_648 hi) ≫
          eqToHom (congrArg t.auxDef_136 (h_step_33586 (i + 1)))) ≫ t.aux_decl_619.aux_sym_1013 i
        = B.aux_decl_619.aux_sym_1013 i ≫
          (σ (B.auxDef_10513 i) (B.aux_le_lem_648 (le_of_lt hi)) ≫
            eqToHom (congrArg t.auxDef_136 (h_step_33586 i))) := by
    intro i hi
    simp only [AuxStruct71.aux_eq_lem_6892]
    exact eq_of_scheme_lem_73 t (h_step_33586 i) (h_step_33586 (i + 1))
      (B.aux_mono_lem_88 (Nat.le_succ i) : B.auxDef_10513 i ≤ B.auxDef_10513 (i + 1))
      (t.aux_mono_lem_88 (Nat.le_succ i) : t.auxDef_10513 i ≤ t.auxDef_10513 (i + 1)) _ _ _
      (h_step_7145 (B.auxDef_10513 i) (B.auxDef_10513 (i + 1))
        (B.aux_mono_lem_88 (Nat.le_succ i) : B.auxDef_10513 i ≤ B.auxDef_10513 (i + 1))
        (B.aux_le_lem_648 hi))
  have h4 : ∀ (i : ℕ) (hi : i < B.aux_sym_10375),
      t.aux_decl_619.center i = schemeSheafDef_75 (σ (B.auxDef_10513 i) (B.aux_le_lem_648 (le_of_lt hi)) ≫
        eqToHom (congrArg t.auxDef_136 (h_step_33586 i))) (B.aux_decl_619.center i) := by
    intro i hi
    simp only [AuxStruct71.aux_eq_lem_8744]
    exact eq_of_scheme_sheaf_lem_295 t (B.center (B.auxDef_10513 i)) (h_step_33586 i) _
      (aux_sym_4296 (B.auxDef_10513 i) (B.aux_lt_lem_726 hi))
  have h5 : ∀ (i : ℕ) (hi : i < B.aux_sym_10375),
      (σ (B.auxDef_10513 (i + 1)) (B.aux_le_lem_648 hi) ≫
          eqToHom (congrArg t.auxDef_136 (h_step_33586 (i + 1)))).ker
        = schemeSheafDef_9 (t.aux_decl_619.aux_sym_1013 i) (t.aux_decl_619.center i)
          (σ (B.auxDef_10513 i) (B.aux_le_lem_648 (le_of_lt hi)) ≫
            eqToHom (congrArg t.auxDef_136 (h_step_33586 i))).ker := by
    intro i hi
    have h_step_1620 : ∀ d : ℕ, B.auxDef_10513 i + 1 ≤ d → d < B.auxDef_10513 (i + 1) → t.center d = ⊤ := by
      intro d aux_sym_1538 aux_sym_5488
      have h_step_12620 : d < B.length := lt_of_lt_of_le aux_sym_5488 (B.aux_le_lem_648 hi)
      exact (aux_sym_8846 d h_step_12620).1 (B.aux_eq_lem_7593 (Nat.lt_of_succ_le aux_sym_1538) aux_sym_5488)
    simp only [AuxStruct71.aux_eq_lem_6892, AuxStruct71.aux_eq_lem_8744]
    exact eq_of_scheme_lem_356 t (h_step_33586 i) (h_step_33586 (i + 1))
      (B.aux_mono_lem_88 (Nat.le_succ i))
      (t.aux_mono_lem_88 (Nat.le_succ i)) _ _
      (key (B.auxDef_10513 i) (B.auxDef_10513 (i + 1)) (B.aux_le_lem_7019 i) h_step_1620
        (B.aux_le_lem_648 hi) (B.aux_lt_lem_726 hi))
  exact ⟨h_step_822, fun i hi => σ (B.auxDef_10513 i) (B.aux_le_lem_648 hi) ≫
    eqToHom (congrArg t.auxDef_136 (h_step_33586 i)), h1, h2, h3, h4, h5⟩

end AuxNs6572
