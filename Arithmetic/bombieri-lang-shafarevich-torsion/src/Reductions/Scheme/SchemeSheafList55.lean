import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafComap14
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafLinearMapMem
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafSubmodule5
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace AuxNs6572

private theorem of_sheaf_list_lem_10 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    AuxNs6492.AuxNs1775 (L ++ [⊤]) L := by
  rw [AuxNs6492.iff_of_scheme_sheaf_lem_17]
  induction L with
  | nil => simp [AuxNs6492.schemeSheafListDef_7]
  | cons D t ih =>
      simp only [AuxNs6492.schemeSheafListDef_7, List.cons_append, List.filter_cons] at ih ⊢
      rw [ih]

private theorem of_scheme_sheaf_lem_312 {X : Scheme.{u}} {A B C : List X.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 A B) (e : C = B) : AuxNs6492.AuxNs1775 A C := by
  subst e
  exact h

private theorem sheaf_eq_of_scheme_lem_11 {X : Scheme.{u}} (J : X.IdealSheafData) (m : ℕ) :
    (⊤ : X.IdealSheafData) ^ m * J = J := by
  have e : (1 : X.IdealSheafData) = ⊤ := rfl
  rw [← e, one_pow, one_mul]

private theorem comap_eq_of_scheme_sheaf_lem_52 {F : ℕ → Scheme.{u}} (G : ∀ n, (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).comap (f ≫ eqToHom (congrArg F h)) = (G a).comap f := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e, Category.comp_id]

private theorem comap_eq_of_scheme_sheaf_lem_76 {F : ℕ → Scheme.{u}} (G : ∀ n, List (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).map (fun D => D.comap (f ≫ eqToHom (congrArg F h)))
      = (G a).map (fun D => D.comap f) := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e]
  simp

private theorem comap_eq_of_scheme_sheaf_lem_46 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs3839 p I m E) (n : ℕ) (hn : n < s.length)
    {W : Scheme.{u}} (f : W ⟶ s.obj (n + 1))
    (h_step_27135 : AlgebraicGeometry.IsNoetherian (s.obj (n + 1)))
    (hf : (s.center n).comap (f ≫ s.map n) = ⊤) :
    (s.ideal n).comap (f ≫ s.map n) = (s.ideal (n + 1)).comap f ∧
      AuxNs6492.AuxNs1775 ((s.boundary (n + 1)).map (fun D => D.comap f))
        ((s.boundary n).map (fun D => D.comap (f ≫ s.map n))) := by
  have := h_step_27135
  have he : ((s.center n).comap (s.map n)).comap f = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp]
    exact hf
  have hST : ∀ D : (s.obj n).IdealSheafData,
      (schemeSheafDef_9 (s.map n) (s.center n) D).comap f = D.comap (f ≫ s.map n) := by
    intro D
    rw [comap_eq_of_scheme_sheaf_lem_157 (s.map n) (s.center n) D f he,
      ← Scheme.IdealSheafData.comap_comp]
  constructor
  · have h1 := s.fld_2193 n hn
    simp only [comap_eq_of_scheme_sheaf_lem_77] at h1
    have h2 := congrArg (fun J : (s.obj (n + 1)).IdealSheafData => J.comap f) h1
    rw [Scheme.IdealSheafData.aux_sym_10190, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, he,
      sheaf_eq_of_scheme_lem_11] at h2
    simpa [Scheme.IdealSheafData.comap_comp] using h2.symm
  · have h_step_55675 : ((fun D : (s.obj (n + 1)).IdealSheafData => D.comap f) ∘
        schemeSheafDef_9 (s.map n) (s.center n))
        = fun D => D.comap (f ≫ s.map n) := by
      funext D
      exact hST D
    rw [s.fld_44 n hn, List.map_append, List.map_map, List.map_cons, List.map_nil,
      comap_eq_of_scheme_sheaf_lem_77, he, h_step_55675]
    exact of_sheaf_list_lem_10 _

namespace AuxNs4672

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def auxDef_10312 {s' : AuxStruct71 X'} {s : AuxStruct71 X} (c : AuxNs4672 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.auxDef_136 j ⟶ s.auxDef_136 i :=
  c.map j hj ≫ s.aux_decl_44 hi

theorem aux_eq_lem_990 {s' : AuxStruct71 X'} {s : AuxStruct71 X} (c : AuxNs4672 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.auxDef_10312 j hj i hi = c.map j hj ≫ s.aux_decl_44 hi := rfl

theorem aux_eq_lem_5025 {s' : AuxStruct71 X'} {s : AuxStruct71 X} (c : AuxNs4672 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) :
    c.auxDef_10312 j hj (c.idx j) le_rfl = c.map j hj := by
  rw [aux_eq_lem_990, AuxStruct71.aux_eq_lem_14093, Category.comp_id]

theorem aux_eq_lem_8796 {s' : AuxStruct71 X'} {s : AuxStruct71 X} (c : AuxNs4672 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j) :
    c.auxDef_10312 j hj i (le_of_lt hi) = c.auxDef_10312 j hj (i + 1) hi ≫ s.aux_sym_1013 i := by
  simp only [aux_eq_lem_990, AuxStruct71.aux_eq_lem_9810, Category.assoc, AuxStruct71.aux_eq_lem_9867]

theorem aux_eq_lem_9228 {s' : AuxStruct71 X'} {s : AuxStruct71 X} (c : AuxNs4672 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.auxDef_10312 j hj i hi ≫ s.aux_sym_535 i = s'.aux_sym_535 j ≫ φ := by
  rw [aux_eq_lem_990, Category.assoc, AuxStruct71.aux_eq_lem_4611]
  exact (c.isPullback j hj).w

private theorem aux_le_lem_10344 {s' : AuxStruct71 X'} {s : AuxStruct71 X}
    (c : AuxNs4672 φ s' s) :
    ∀ b : ℕ, b ≤ s'.length → ∀ a : ℕ, a ≤ b → c.idx a ≤ c.idx b := by
  intro b
  induction b with
  | zero =>
      intro _ a ha
      rw [Nat.le_zero.1 ha]
  | succ n ih =>
      intro hb a ha
      rcases Nat.lt_or_ge a (n + 1) with h | h
      · exact le_trans (ih (Nat.le_of_succ_le hb) a (Nat.lt_succ_iff.1 h))
          (le_of_lt (c.fld_1596 n hb))
      · have hae : a = n + 1 := le_antisymm ha h
        subst hae
        exact le_rfl

theorem aux_le_lem_3443 {s' : AuxStruct71 X'} {s : AuxStruct71 X} (c : AuxNs4672 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) : c.idx j ≤ s.length := by
  rcases Nat.lt_or_ge j s'.length with h | h
  · exact le_of_lt (c.fld_1214 j h)
  · have h_step_48618 : j = s'.length := le_antisymm hj h
    subst h_step_48618
    exact le_of_eq c.fld_128

theorem comap_eq_lem_19 {s' : AuxStruct71 X'} {s : AuxStruct71 X}
    (c : AuxNs4672 φ s' s) (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j)
    (h_step_43945 : ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i) :
    (s.center i).comap (c.auxDef_10312 j hj i (le_of_lt hi)) = ⊤ := by
  have hilt : i < s.length := lt_of_lt_of_le hi (c.aux_le_lem_3443 j hj)
  have hw : c.auxDef_10312 j hj i (le_of_lt hi) ≫ s.aux_sym_535 i = s'.aux_sym_535 j ≫ φ :=
    c.aux_eq_lem_9228 j hj i (le_of_lt hi)
  rw [Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10]
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  rw [Scheme.IdealSheafData.support_comap] at hy
  refine c.omitted i hilt h_step_43945 _ hy ((s'.aux_sym_535 j).base y) ?_
  have hb : (c.auxDef_10312 j hj i (le_of_lt hi) ≫ s.aux_sym_535 i).base y
      = (s'.aux_sym_535 j ≫ φ).base y := by rw [hw]
  simpa using hb.symm

theorem aux_lt_lem_1291 {s' : AuxStruct71 X'} {s : AuxStruct71 X}
    (c : AuxNs4672 φ s' s) (j : ℕ) (hj : j + 1 ≤ s'.length) (i : ℕ)
    (hlo : c.idx j < i) (hhi : i < c.idx (j + 1)) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' h_step_12015
  rcases Nat.lt_or_ge j' (j + 1) with h | h
  · have hm := aux_le_lem_10344 c j (Nat.le_of_succ_le hj) j' (Nat.lt_succ_iff.1 h)
    omega
  · have hm := aux_le_lem_10344 c j' (le_of_lt hj') (j + 1) h
    omega

theorem aux_lt_lem_682 {s' : AuxStruct71 X'} {s : AuxStruct71 X}
    (c : AuxNs4672 φ s' s) (i : ℕ) (hi : i < c.idx 0) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' h_step_12015
  have hm := aux_le_lem_10344 c j' (le_of_lt hj') 0 (Nat.zero_le _)
  omega

theorem aux_lem_31348 {s' : AuxStruct71 X'} {s : AuxStruct71 X} (c : AuxNs4672 φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Flat (c.map j hj) := by
  have h : MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Flat) := inferInstance
  exact h.of_isPullback (c.isPullback j hj).flip inferInstance

theorem aux_sym_3721 {s' : AuxStruct71 X'} {s : AuxStruct71 X} (c : AuxNs4672 φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j < s'.length) :
    IsPullback (c.auxDef_10312 (j + 1) hj (c.idx j + 1) (c.fld_1596 j hj))
      (s'.aux_sym_1013 j) (s.aux_sym_1013 (c.idx j)) (c.map j (le_of_lt hj)) := by
  have h_step_32635 : c.idx j < s.length := c.fld_1214 j hj
  have hbl : AuxNs5124 (s.aux_sym_1013 (c.idx j)) (s.center (c.idx j)) :=
    s.aux_lem_28122 _ h_step_32635
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.aux_lem_31348 j (le_of_lt hj)
  have hbj : AuxNs5124 (s'.aux_sym_1013 j) (s'.center j) := s'.aux_lem_28122 j hj
  have h_step_22171 : AuxNs5124 (s'.aux_sym_1013 j) ((s.center (c.idx j)).comap (c.map j (le_of_lt hj))) := by
    rw [← c.fld_176 j hj]
    exact hbj
  obtain ⟨q, hq, hsq⟩ := hbl.eq_of_scheme_sheaf_lem_219 (c.map j (le_of_lt hj)) h_step_22171
  have h_step_17091 : AuxNs5008 ((s'.center j).comap (s'.aux_sym_1013 j)) := by
    unfold AuxNs6572.AuxNs5124 at hbj
    exact hbj.1
  have h_step_47782 : AuxNs5008
      ((s.center (c.idx j)).comap (s'.aux_sym_1013 j ≫ c.map j (le_of_lt hj))) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, ← c.fld_176 j hj]
    exact h_step_17091
  have aux_sym_5024 : c.auxDef_10312 (j + 1) hj (c.idx j + 1) (c.fld_1596 j hj) ≫ s.aux_sym_1013 (c.idx j)
      = s'.aux_sym_1013 j ≫ c.map j (le_of_lt hj) := by
    rw [← c.aux_eq_lem_8796 (j + 1) hj (c.idx j) (c.fld_1596 j hj), aux_eq_lem_990]
    exact (c.step j hj).symm
  have heq : c.auxDef_10312 (j + 1) hj (c.idx j + 1) (c.fld_1596 j hj) = q :=
    hbl.aux_eq_lem_244 h_step_47782 aux_sym_5024 hq
  rw [heq]
  exact hsq

private def schemeSheafListDef_24 {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : AuxNs3839 p I m E) (s' : AuxNs3839 q I' m E')
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.obj j ⟶ s.obj i :=
  c.auxDef_10312 j hj i hi

private def schemeSheafListDef_47 {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : AuxNs3839 p I m E) (s' : AuxNs3839 q I' m E')
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (j : ℕ) (hj : j ≤ s'.length) : s'.obj j ⟶ s.obj (c.idx j) :=
  c.map j hj

private theorem eq_of_scheme_sheaf_lem_111 {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : AuxNs3839 p I m E) (s' : AuxNs3839 q I' m E')
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    schemeSheafListDef_24 s s' c j hj i hi ≫ s.proj i = s'.proj j ≫ g := by
  have h := c.aux_eq_lem_9228 j hj i hi
  rw [AuxNs3839.aux_eq_lem_9523, AuxNs3839.aux_eq_lem_9523] at h
  exact h

private theorem eq_of_scheme_sheaf_lem_71 {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : AuxNs3839 p I m E) (s' : AuxNs3839 q I' m E')
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (j : ℕ) (hj : j ≤ s'.length) :
    schemeSheafListDef_24 s s' c j hj (c.idx j) le_rfl = schemeSheafListDef_47 s s' c j hj :=
  c.aux_eq_lem_5025 j hj

theorem comap_eq_of_scheme_sheaf_lem_119 {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
    {g : Y ⟶ X} [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : AuxNs3839 p I m E) (s' : AuxNs3839 q I' m E')
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (hI : I' = I.comap g)
    (hE : AuxNs6492.AuxNs1775 E' (E.map (fun D => D.comap g)))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109 ∧
      AuxNs6492.AuxNs1775 (s'.boundary s'.length)
        ((s.boundary s.length).map (fun D => D.comap c.auxDef_109)) := by
  subst hI
  have h_step_51110 : ∀ (j : ℕ) (hj : j ≤ s'.length) (b : ℕ) (hb : b ≤ c.idx j) (a : ℕ) (hab : a ≤ b),
      (∀ t : ℕ, a ≤ t → t < b → ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ t) →
        (s.ideal a).comap (schemeSheafListDef_24 s s' c j hj a (le_trans hab hb)) =
            (s.ideal b).comap (schemeSheafListDef_24 s s' c j hj b hb) ∧
          AuxNs6492.AuxNs1775
            ((s.boundary a).map (fun D => D.comap (schemeSheafListDef_24 s s' c j hj a (le_trans hab hb))))
            ((s.boundary b).map (fun D => D.comap (schemeSheafListDef_24 s s' c j hj b hb))) := by
    intro j hj b
    induction b with
    | zero =>
        intro hb a hab _
        have ha0 : a = 0 := Nat.le_zero.1 hab
        subst ha0
        exact ⟨rfl, AuxNs6492.AuxNs1775.aux_sym_169 _⟩
    | succ nn ihb =>
        intro hb a hab h_step_51652
        rcases Nat.lt_or_ge a (nn + 1) with h | h
        · have han : a ≤ nn := Nat.lt_succ_iff.1 h
          have hnb : nn ≤ c.idx j := le_trans (Nat.le_succ nn) hb
          obtain ⟨aux_sym_7635, aux_sym_8407⟩ := ihb hnb a han (fun t ht aux_sym_4050 => h_step_51652 t ht (Nat.lt_succ_of_lt aux_sym_4050))
          have hnlt : nn < c.idx j := lt_of_lt_of_le (Nat.lt_succ_self nn) hb
          have hlen : c.idx j ≤ s.length := c.aux_le_lem_3443 j hj
          have h_step_42865 : nn < s.length := lt_of_lt_of_le hnlt hlen
          have h_step_47879 : (s.center nn).comap (schemeSheafListDef_24 s s' c j hj nn hnb) = ⊤ := by
            have h0 := c.comap_eq_lem_19 j hj nn hnlt (h_step_51652 nn han (Nat.lt_succ_self nn))
            rw [AuxNs3839.aux_eq_lem_8556] at h0
            exact h0
          have hmt : schemeSheafListDef_24 s s' c j hj nn hnb
              = schemeSheafListDef_24 s s' c j hj (nn + 1) hb ≫ s.map nn := by
            have h0 := c.aux_eq_lem_8796 j hj nn hnlt
            rw [AuxNs3839.aux_eq_lem_12104] at h0
            exact h0
          have h_step_47489 : (s.center nn).comap
              (schemeSheafListDef_24 s s' c j hj (nn + 1) hb ≫ s.map nn) = ⊤ := by
            rw [← hmt]
            exact h_step_47879
          obtain ⟨aux_sym_4725, aux_sym_6691⟩ := comap_eq_of_scheme_sheaf_lem_46 s nn h_step_42865 (schemeSheafListDef_24 s s' c j hj (nn + 1) hb)
            (hN (nn + 1) h_step_42865) h_step_47489
          constructor
          · refine aux_sym_7635.trans ?_
            rw [hmt]
            exact aux_sym_4725
          · refine aux_sym_8407.trans ?_
            rw [hmt]
            exact aux_sym_6691.symm
        · have hae : a = nn + 1 := le_antisymm hab h
          subst hae
          exact ⟨rfl, AuxNs6492.AuxNs1775.aux_sym_169 _⟩
  have main : ∀ (j : ℕ) (hj : j ≤ s'.length),
      s'.ideal j = (s.ideal (c.idx j)).comap (schemeSheafListDef_47 s s' c j hj) ∧
        AuxNs6492.AuxNs1775 (s'.boundary j)
          ((s.boundary (c.idx j)).map (fun D => D.comap (schemeSheafListDef_47 s s' c j hj))) := by
    intro j
    induction j with
    | zero =>
        intro hj0
        have hz : (0 : ℕ) ≤ c.idx 0 := Nat.zero_le _
        obtain ⟨r1, r2⟩ := h_step_51110 0 hj0 (c.idx 0) le_rfl 0 hz
          (fun t _ ht => c.aux_lt_lem_682 t ht)
        have hmi : schemeSheafListDef_24 s s' c 0 hj0 (c.idx 0) le_rfl = schemeSheafListDef_47 s s' c 0 hj0 :=
          eq_of_scheme_sheaf_lem_71 s s' c 0 hj0
        have e1 : s'.ideal 0 = (s.ideal 0).comap (schemeSheafListDef_24 s s' c 0 hj0 0 hz) := by
          rw [s'.aux_sym_3230, s.aux_sym_3230, ← s.proj_zero, ← s'.proj_zero,
            ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
            eq_of_scheme_sheaf_lem_111]
        constructor
        · refine e1.trans ?_
          rw [← hmi]
          exact r1
        · have aux_sym_5060 : AuxNs6492.AuxNs1775
              (E'.map (fun D => D.comap (s'.proj 0)))
              ((E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))) :=
            AuxNs6492.AuxNs1775.map _ (by simp) hE
          have hlist : (E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))
              = (E.map (fun D => D.comap (s.proj 0))).map
                (fun D => D.comap (schemeSheafListDef_24 s s' c 0 hj0 0 hz)) := by
            simp only [List.map_map]
            apply List.map_congr_left
            intro D _
            simp only [Function.comp_apply]
            rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
              eq_of_scheme_sheaf_lem_111]
          have aux_sym_989 : s'.boundary 0 = E'.map (fun D => D.comap (s'.proj 0)) := by
            rw [s'.boundary_zero, ← s'.proj_zero]
          have h_step_47725 : s.boundary 0 = E.map (fun D => D.comap (s.proj 0)) := by
            rw [s.boundary_zero, ← s.proj_zero]
          rw [aux_sym_989]
          refine aux_sym_5060.trans ?_
          rw [hlist, ← h_step_47725, ← hmi]
          exact r2
    | succ n ih =>
        intro hj
        have hn : n < s'.length := hj
        have hnle : n ≤ s'.length := le_of_lt hn
        obtain ⟨h_step_15401, h_step_53008⟩ := ih hnle
        have h_step_32635 : c.idx n < s.length := c.fld_1214 n hn
        have h_step_33749 : c.idx n < c.idx (n + 1) := c.fld_1596 n hn
        have aux_sym_4296 : s'.center n = (s.center (c.idx n)).comap (schemeSheafListDef_47 s s' c n hnle) := by
          have h0 := c.fld_176 n hn
          rw [AuxNs3839.aux_eq_lem_8556, AuxNs3839.aux_eq_lem_8556] at h0
          exact h0
        have hsq : IsPullback (schemeSheafListDef_24 s s' c (n + 1) hj (c.idx n + 1) h_step_33749) (s'.map n)
            (s.map (c.idx n)) (schemeSheafListDef_47 s s' c n hnle) := by
          have h0 := c.aux_sym_3721 n hn
          rw [AuxNs3839.aux_eq_lem_12104, AuxNs3839.aux_eq_lem_12104] at h0
          exact h0
        have hw := hsq.w
        have h_step_36500 : (s'.center n).comap (s'.map n)
            = ((s.center (c.idx n)).comap (s.map (c.idx n))).comap
              (schemeSheafListDef_24 s s' c (n + 1) hj (c.idx n + 1) h_step_33749) := by
          rw [aux_sym_4296, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw]
        have aux_sym_3522 : AuxNs5124 (s.map (c.idx n)) (s.center (c.idx n)) := s.fld_1324 _ h_step_32635
        have hb' : AuxNs5124 (s'.map n) (s'.center n) := s'.fld_1324 n hn
        have h_step_47782 : AuxNs5008 ((s'.center n).comap (s'.map n)) := by
          unfold AuxNs6572.AuxNs5124 at hb'
          exact hb'.1
        have h_step_28275 : s'.ideal (n + 1)
            = (s.ideal (c.idx n + 1)).comap
              (schemeSheafListDef_24 s s' c (n + 1) hj (c.idx n + 1) h_step_33749) := by
          refine (h_step_47782.pow m).aux_eq_lem_5972 ?_
          have h1 := s'.fld_2193 n hn
          have h2 := s.fld_2193 (c.idx n) h_step_32635
          simp only [comap_eq_of_scheme_sheaf_lem_77] at h1 h2
          rw [h1, h_step_15401, ← Scheme.IdealSheafData.comap_comp, ← hw,
            Scheme.IdealSheafData.comap_comp, ← h2, Scheme.IdealSheafData.aux_sym_10190,
            Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, ← h_step_36500]
        have : AlgebraicGeometry.Flat (schemeSheafListDef_47 s s' c n hnle) := c.aux_lem_31348 n hnle
        have := hN (c.idx n + 1) h_step_32635
        have := hN' (n + 1) hj
        have hST : ∀ D : (s.obj (c.idx n)).IdealSheafData,
            (schemeSheafDef_9 (s.map (c.idx n)) (s.center (c.idx n)) D).comap
                (schemeSheafListDef_24 s s' c (n + 1) hj (c.idx n + 1) h_step_33749)
              = schemeSheafDef_9 (s'.map n) (s'.center n) (D.comap (schemeSheafListDef_47 s s' c n hnle)) := by
          intro D
          rw [comap_eq_of_scheme_sheaf_lem_159 (s.map (c.idx n))
            (schemeSheafListDef_47 s s' c n hnle) (s'.map n)
            (schemeSheafListDef_24 s s' c (n + 1) hj (c.idx n + 1) h_step_33749) hsq
            (s.center (c.idx n)) D aux_sym_3522, ← aux_sym_4296]
        have aux_sym_4104 : ((s.boundary (c.idx n)).map (fun D => D.comap (schemeSheafListDef_47 s s' c n hnle))).map
              (schemeSheafDef_9 (s'.map n) (s'.center n)) ++ [(s'.center n).comap (s'.map n)]
            = (s.boundary (c.idx n + 1)).map
              (fun D => D.comap (schemeSheafListDef_24 s s' c (n + 1) hj (c.idx n + 1) h_step_33749)) := by
          rw [s.fld_44 (c.idx n) h_step_32635, List.map_append, List.map_map, List.map_map,
            List.map_cons, List.map_nil, comap_eq_of_scheme_sheaf_lem_77, ← h_step_36500]
          congr 1
          apply List.map_congr_left
          intro D _
          exact (hST D).symm
        have hB1 : AuxNs6492.AuxNs1775 (s'.boundary (n + 1))
            (((s.boundary (c.idx n)).map (fun D => D.comap (schemeSheafListDef_47 s s' c n hnle))).map
              (schemeSheafDef_9 (s'.map n) (s'.center n)) ++
                [(s'.center n).comap (s'.map n)]) := by
          rw [s'.fld_44 n hn, comap_eq_of_scheme_sheaf_lem_77]
          exact AuxNs982.of_sheaf_list_lem_59
            (AuxNs6492.AuxNs1775.map _ (sheaf_eq_of_scheme_lem_14 _ _) h_step_53008)
            (AuxNs6492.AuxNs1775.aux_sym_169 _)
        obtain ⟨r1, r2⟩ := h_step_51110 (n + 1) hj (c.idx (n + 1)) le_rfl (c.idx n + 1) h_step_33749
          (fun t ht aux_sym_4050 => c.aux_lt_lem_1291 n hj t (by omega) aux_sym_4050)
        have hmi :
            schemeSheafListDef_24 s s' c (n + 1) hj (c.idx (n + 1)) le_rfl = schemeSheafListDef_47 s s' c (n + 1) hj :=
          eq_of_scheme_sheaf_lem_71 s s' c (n + 1) hj
        constructor
        · refine h_step_28275.trans ?_
          rw [← hmi]
          exact r1
        · refine hB1.trans ?_
          rw [aux_sym_4104, ← hmi]
          exact r2
  obtain ⟨h_step_24723, h_step_9677⟩ := main s'.length le_rfl
  have e1 : (s.ideal s.length).comap c.auxDef_109
      = (s.ideal (c.idx s'.length)).comap (schemeSheafListDef_47 s s' c s'.length le_rfl) :=
    comap_eq_of_scheme_sheaf_lem_52 (F := s.auxDef_2183.toAuxStruct71.auxDef_136) (fun n => s.ideal n) c.fld_128
      (c.map s'.length le_rfl)
  have e2 : (s.boundary s.length).map (fun D => D.comap c.auxDef_109)
      = (s.boundary (c.idx s'.length)).map
        (fun D => D.comap (schemeSheafListDef_47 s s' c s'.length le_rfl)) :=
    comap_eq_of_scheme_sheaf_lem_76 (F := s.auxDef_2183.toAuxStruct71.auxDef_136) (fun n => s.boundary n) c.fld_128
      (c.map s'.length le_rfl)
  exact ⟨h_step_24723.trans e1.symm, of_scheme_sheaf_lem_312 h_step_9677 e2⟩

end AuxNs4672

end AuxNs6572

end
