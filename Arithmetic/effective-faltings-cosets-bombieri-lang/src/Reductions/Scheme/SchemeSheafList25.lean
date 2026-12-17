import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafListDefs2
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafComap8
import Reductions.Scheme.SchemeSheafListDefs11
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafListEq20
import Reductions.Scheme.SchemeSheafList3
import Reductions.Scheme.SchemeSheafComapEq16
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafListEq2
import Reductions.Scheme.SchemeSheafList55
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private def schemeDef_74 {T : AuxNs6492.{u}} {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (hT : T.AuxNs91) : AuxNs3259 T g where
  scheme_fld_23 := T.scheme
  scheme_fld_5 := Y
  aux_sym_1010 := 𝟙 T.scheme
  aux_sym_535 := T.aux_sym_535
  ideal := T.ideal
  mult := T.mult
  boundary := T.boundary
  left := g
  top := 𝟙 Y
  fld_2102 := Category.id_comp T.aux_sym_535
  dim_le := le_rfl
  isPullback := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  valid := hT

theorem comap_eq_of_scheme_sheaf_lem_169 (hinv : SchemeSheafListStruct6.{u}) (F : AuxNs588.{u}) (n : ℕ)
    (T : AuxNs6492.{u}) (hT : T.AuxNs91) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (hbc : SchemeStruct10 hinv F n T g k' q)
    (A : T.scheme.IdealSheafData) (y : ↥Y) :
    aux_sym_9990 (A.comap g) y = aux_sym_9990 A (g.base y) :=
  AuxNs3259.comap_eq_of_sheaf_lem_10 (schemeDef_74 g hT) hT hbc.order A y

theorem comap_eq_of_scheme_lem_13 (hinv : SchemeSheafListStruct6.{u})
    (F : AuxNs588.{u}) (n : ℕ) (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (hbc : SchemeStruct10 hinv F n T g k' q)
    (h : aux_sym_2398 T.ideal T.mult = ∅) :
    aux_sym_2398 (T.ideal.comap g) T.mult = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (iff_of_sheaf_lem_16 (T.ideal.comap g) T.mult y).1 hy
  rw [comap_eq_of_scheme_sheaf_lem_169 hinv F n T hT g k' q hbc T.ideal y] at hy'
  have hmem := (iff_of_sheaf_lem_16 T.ideal T.mult _).2 hy'
  rw [h] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

private theorem aux_lem_23975 (T : AuxNs6492.{u}) (s : T.AuxNs274) (i : ℕ) :
    T.aux_sym_217 s i =
      AuxNs6492.mk T.base (s.auxDef_136 i) (s.aux_sym_535 i ≫ T.aux_sym_535) (s.ideal i) T.mult
        (s.boundary i) := rfl

theorem AuxNs4130.aux_le_lem_9393 (aux_sym_6613 : AuxNs4130.{u})
    (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    schemeDef_59 (s.obj s.length) ≤ T.dim :=
  aux_sym_6613.fld_87 T hT s.auxDef_2183 s.length le_rfl

theorem AuxNs4130.aux_lem_20047 (aux_sym_6613 : AuxNs4130.{u}) (T : AuxNs6492.{u})
    (hT : T.AuxNs91) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (AuxNs6492.mk T.base (s.obj s.length) (s.proj s.length ≫ T.aux_sym_535)
      (s.ideal s.length) T.mult (s.boundary s.length)).AuxNs91 := by
  have h := aux_sym_6613.fld_2573 T hT s.auxDef_2183 s.length le_rfl
  rw [aux_lem_23975 T s.auxDef_2183 s.length,
    eq_of_scheme_sheaf_lem_339 s s.length] at h
  exact h

private theorem of_scheme_sheaf_lem_222 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E : List X.IdealSheafData} (hI : I₁ = I₂) (hm : m₁ = m₂)
    (h : (AuxNs6492.mk k X p I₁ m₁ E).AuxNs91) : (AuxNs6492.mk k X p I₂ m₂ E).AuxNs91 := by
  subst hI
  subst hm
  exact h

def AuxNs4672.auxDef_5428 {T T' : AuxNs6492.{u}} (g : T'.scheme ⟶ T.scheme)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (hdim : schemeDef_59 (s.obj s.length) ≤ T.dim)
    (aux_sym_1515 : (AuxNs6492.mk T.base (s.obj s.length) (s.proj s.length ≫ T.aux_sym_535)
      (s.ideal s.length) T.mult (s.boundary s.length)).AuxNs91) :
    AuxNs3259 T g where
  scheme_fld_23 := s.obj s.length
  scheme_fld_5 := s'.obj s'.length
  aux_sym_1010 := s.proj s.length
  aux_sym_535 := s.proj s.length ≫ T.aux_sym_535
  ideal := s.ideal s.length
  mult := T.mult
  boundary := s.boundary s.length
  left := c.auxDef_109
  top := s'.proj s'.length
  fld_2102 := rfl
  dim_le := hdim
  isPullback := by
    have h := c.aux_lem_13384
    rwa [eq_of_scheme_sheaf_lem_339, eq_of_scheme_sheaf_lem_339] at h
  valid := aux_sym_1515

theorem comap_eq_lem_46 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A : AuxNs588.{u}) (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (h_step_7343 : T.dim ≤ n) (h_step_22228 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_4509 : T'.ideal = T.ideal.comap g)
    (h_step_9771 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_53799 : s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109)
    (h_step_49622 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.auxDef_109)) :
    sheafDef_22 T' s' = (sheafDef_22 T s).comap c.auxDef_109 := by
  have aux_sym_6613 := hG.fld_1983
  have h_step_30676 := AuxNs4130.aux_le_lem_9393 aux_sym_6613 T hT s
  have h_step_18696 := AuxNs4130.aux_lem_20047 aux_sym_6613 T hT s
  have h_step_638 := AuxNs4130.aux_lem_20047 aux_sym_6613 T' hT' s'
  have h_step_46424 := of_scheme_sheaf_lem_222 h_step_53799 h_step_5457 h_step_638
  have h_step_7688 := hbc.fld_2783 (AuxNs4672.auxDef_5428 g s s' c h_step_30676 h_step_18696)
    (s'.boundary s'.length) h_step_49622.symm h_step_46424
  have h0 : sheafDef_22 T' s' = sheafListDef_9 (s'.boundary s'.length) (s'.ideal s'.length) :=
    rfl
  have h1 : sheafDef_22 T s = sheafListDef_9 (s.boundary s.length) (s.ideal s.length) := rfl
  rw [h0, h1, h_step_53799]
  exact h_step_7688

theorem le_of_comap_lem (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A : AuxNs588.{u}) (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_53799 : s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109)
    (h_step_49622 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.auxDef_109)) :
    auxDef_8301 T' s' ≤ auxDef_8301 T s := by
  have key : sheafDef_22 T' s' = (sheafDef_22 T s).comap c.auxDef_109 :=
    comap_eq_lem_46 hG hinv n A T T' g hT hT' hdim h_step_302 h_step_5457 h_step_30888
      h_step_19076 hbc s s' c h_step_53799 h_step_49622
  have hvalid : (AuxNs6492.mk T.base (s.obj s.length) (s.auxDef_2183.schemeDef_142 s.length)
      (s.ideal s.length) T.mult (s.boundary s.length)).AuxNs91 :=
    hG.fld_1983.fld_2573 T hT s.auxDef_2183 s.length le_rfl
  have h_step_26621 : ∀ (J : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      aux_sym_9990 (J.comap c.auxDef_109) y = aux_sym_9990 J (c.auxDef_109.base y) :=
    hbc.order (s.obj s.length) (s.auxDef_2183.toAuxStruct71.aux_sym_535 s.length)
      (s.auxDef_2183.schemeDef_142 s.length) (s.ideal s.length) (s.boundary s.length) hvalid
      (AuxNs4161.aux_eq_lem_10800 s.auxDef_2183 s.length).symm
      (s'.obj s'.length) c.auxDef_109 (s'.auxDef_2183.toAuxStruct71.aux_sym_535 s'.length)
      c.aux_lem_13384
  have h_step_7688 : ∀ y : ↥(s'.obj s'.length),
      aux_sym_9990 (sheafDef_22 T' s') y ≤ (auxDef_8301 T s : ℕ∞) := by
    intro y
    have h1 : aux_sym_9990 (sheafDef_22 T' s') y
        = aux_sym_9990 (sheafDef_22 T s) (c.auxDef_109.base y) :=
      (congrArg (fun I : (s'.obj s'.length).IdealSheafData => aux_sym_9990 I y) key).trans
        (h_step_26621 (sheafDef_22 T s) y)
    exact le_of_eq_of_le h1
      (aux_le_lem_4815 hG hT s (c.auxDef_109.base y))
  show sSup {m : ℕ | ∃ x : ↥(s'.obj s'.length), (m : ℕ∞) ≤ aux_sym_9990 (sheafDef_22 T' s') x}
      ≤ auxDef_8301 T s
  refine csSup_le' ?_
  intro m hm
  obtain ⟨y, hy⟩ := hm
  have hcast : (m : ℕ∞) ≤ (auxDef_8301 T s : ℕ∞) := hy.trans (h_step_7688 y)
  exact_mod_cast hcast

private theorem le_of_scheme_sheaf_lem_66 {X : Scheme.{u}} (N : X.IdealSheafData) (S : Set ↥X)
    (K : ℕ) (h : ∀ m : ℕ, ∀ x ∈ S, (m : ℕ∞) ≤ aux_sym_9990 N x → m ≤ K) :
    sheafDef_16 N S ≤ K := by
  unfold sheafDef_16
  refine csSup_le' ?_
  intro m hmem
  obtain ⟨x, hx, h_step_54988⟩ := hmem
  exact h m x hx h_step_54988

theorem le_of_comap_lem_3 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A : AuxNs588.{u}) (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_53799 : s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109)
    (h_step_49622 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.auxDef_109)) :
    aux_sym_8295 T' s' ≤ aux_sym_8295 T s := by
  have aux_sym_6613 := hG.fld_1983
  have h_step_30676 := AuxNs4130.aux_le_lem_9393 aux_sym_6613 T hT s
  have h_step_18696 := AuxNs4130.aux_lem_20047 aux_sym_6613 T hT s
  have h_step_3987 : ∀ (h_step_39319 : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      aux_sym_9990 (h_step_39319.comap c.auxDef_109) y = aux_sym_9990 h_step_39319 (c.auxDef_109.base y) :=
    fun h_step_39319 y =>
      AuxNs3259.comap_eq_of_sheaf_lem_10 (AuxNs4672.auxDef_5428 g s s' c h_step_30676 h_step_18696) hT
        hbc.order h_step_39319 y
  have hNM : sheafDef_22 T' s' = (sheafDef_22 T s).comap c.auxDef_109 :=
    comap_eq_lem_46 hG hinv n A T T' g hT hT' hdim h_step_302 h_step_5457 h_step_30888
      h_step_19076 hbc s s' c h_step_53799 h_step_49622
  have h_step_7688 : aux_sym_8295 T' s' =
      sheafDef_16 (sheafDef_22 T' s') (aux_sym_2398 (s'.ideal s'.length) T'.mult) := rfl
  rw [h_step_7688]
  refine le_of_scheme_sheaf_lem_66 _ _ _ ?_
  intro m x' hx' hm
  have hEq1 : aux_sym_9990 (s'.ideal s'.length) x' = aux_sym_9990 (s.ideal s.length) (c.auxDef_109.base x') :=
    (congrArg (fun I => aux_sym_9990 I x') h_step_53799).trans (h_step_3987 (s.ideal s.length) x')
  have h_step_682 : aux_sym_9990 (sheafDef_22 T' s') x'
      = aux_sym_9990 (sheafDef_22 T s) (c.auxDef_109.base x') :=
    (congrArg (fun I => aux_sym_9990 I x') hNM).trans (h_step_3987 (sheafDef_22 T s) x')
  have h1 : ((T'.mult : ℕ) : ℕ∞) ≤ aux_sym_9990 (s'.ideal s'.length) x' :=
    (iff_of_sheaf_lem_16 _ _ _).1 hx'
  have h_step_17254 : ((T.mult : ℕ) : ℕ∞) = ((T'.mult : ℕ) : ℕ∞) := by rw [h_step_5457]
  have h3 : ((T.mult : ℕ) : ℕ∞) ≤ aux_sym_9990 (s.ideal s.length) (c.auxDef_109.base x') :=
    h_step_17254.trans_le (h1.trans_eq hEq1)
  have h_step_52958 : c.auxDef_109.base x' ∈ aux_sym_2398 (s.ideal s.length) T.mult :=
    (iff_of_sheaf_lem_16 _ _ _).2 h3
  have hle := aux_le_lem_9690 hG hT s (c.auxDef_109.base x') h_step_52958
  have hfin : ((m : ℕ) : ℕ∞) ≤ ((aux_sym_8295 T s : ℕ) : ℕ∞) := (hm.trans_eq h_step_682).trans hle
  exact_mod_cast hfin

private theorem le_of_scheme_sheaf_lem_94 {X : Scheme.{u}} (N : X.IdealSheafData)
    (x₀ : ↥X)
    (hbound : ∀ x : ↥X,
      aux_sym_9990 N x ≤ ((sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ aux_sym_9990 N y} : ℕ) : ℕ∞)) :
    (aux_sym_2398 N (sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ aux_sym_9990 N y})).Nonempty := by
  have aux_sym_8036 : {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ aux_sym_9990 N y}.Nonempty := by
    refine ⟨0, x₀, ?_⟩
    simp
  have hbdd : BddAbove {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ aux_sym_9990 N y} := by
    refine ⟨sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ aux_sym_9990 N y}, ?_⟩
    intro m hm
    obtain ⟨y, hy⟩ := hm
    have h := hy.trans (hbound y)
    exact_mod_cast h
  obtain ⟨y, hy⟩ := Nat.sSup_mem aux_sym_8036 hbdd
  exact ⟨y, (iff_of_sheaf_lem_16 N _ y).2 hy⟩

theorem of_comap_lem_4 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A : AuxNs588.{u}) (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_53799 : s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109)
    (h_step_49622 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.auxDef_109))
    (hcont : auxDef_10548 T' s') : auxDef_10548 T s := by
  have hle : auxDef_8301 T' s' ≤ auxDef_8301 T s :=
    le_of_comap_lem hG hinv n A T T' g hT hT' hdim h_step_302 h_step_5457 h_step_30888 h_step_19076 hbc s s'
      c h_step_53799 h_step_49622
  unfold auxDef_10548 at hcont ⊢
  obtain ⟨h1, h2⟩ := hcont
  obtain ⟨x', -⟩ := h2
  rw [h_step_5457] at h1
  refine ⟨le_trans h1 hle, ?_⟩
  have hbound : ∀ x : ↥(s.obj s.length),
      aux_sym_9990 (sheafDef_22 T s) x ≤ ((auxDef_8301 T s : ℕ) : ℕ∞) :=
    fun x => aux_le_lem_4815 hG hT s x
  exact le_of_scheme_sheaf_lem_94 (sheafDef_22 T s) (c.auxDef_109.base x') hbound

theorem of_comap_lem_2 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A : AuxNs588.{u}) (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_53799 : s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109)
    (h_step_49622 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.auxDef_109))
    (hcont : auxDef_5721 T' s') : auxDef_5721 T s := by
  have hle : aux_sym_8295 T' s' ≤ aux_sym_8295 T s :=
    le_of_comap_lem_3 hG hinv n A T T' g hT hT' hdim h_step_302 h_step_5457 h_step_30888 h_step_19076 hbc
      s s' c h_step_53799 h_step_49622
  unfold auxDef_5721 at hcont ⊢
  omega

private theorem comap_eq_of_scheme_sheaf_lem_15 {A B : Scheme.{u}} (f : A ⟶ B) (N J : B.IdealSheafData)
    (a b : ℕ) : (N ^ a ⊔ J ^ b).comap f = (N.comap f) ^ a ⊔ (J.comap f) ^ b := by
  simp only [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]

private theorem comap_eq_of_scheme_sheaf_lem_87 {A B : Scheme.{u}} (f : A ⟶ B)
    (N₁ N₂ : B.IdealSheafData) (M₁ M₂ : A.IdealSheafData) (a a' b b' : ℕ)
    (h₁ : M₁ = N₁.comap f) (h₂ : M₂ = N₂.comap f) (ha : a = a') (hb : b = b') :
    M₁ ^ a ⊔ M₂ ^ b = (N₁ ^ a' ⊔ N₂ ^ b').comap f := by
  subst h₁
  subst h₂
  subst ha
  subst hb
  exact (comap_eq_of_scheme_sheaf_lem_15 f N₁ N₂ _ _).symm

theorem comap_eq_lem_37 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A : AuxNs588.{u}) (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_53799 : s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109)
    (h_step_49622 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.auxDef_109))
    (h_step_11102 : aux_sym_8295 T' s' = aux_sym_8295 T s) :
    sheafDef_14 T' s' = (sheafDef_14 T s).comap c.auxDef_109 := by
  have hNM := comap_eq_lem_46 hG hinv n A T T' g hT hT' hdim h_step_302
    h_step_5457 h_step_30888 h_step_19076 hbc s s' c h_step_53799 h_step_49622
  unfold sheafDef_14
  exact comap_eq_of_scheme_sheaf_lem_87 _ _ _ _ _ T'.mult T.mult (aux_sym_8295 T' s') (aux_sym_8295 T s)
    hNM h_step_53799 h_step_5457 h_step_11102

private theorem eq_of_sheaf_lem_39 (hinv : SchemeSheafListStruct6.{u})
    (T : AuxNs6492.{u}) (rc : (S : AuxNs6492.{u}) → S.dim ≤ T.dim → S.AuxNs274)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (sheafDef_13 T s J μ).dim ≤ T.dim)
    (h : sheafOptionDef s J μ (rc (sheafDef_13 T s J μ) hd) = none) :
    sheafDef_19 hinv T rc s J μ = s := by
  have h1 : sheafDef_19 hinv T rc s J μ = sheafDef_5 hinv s J μ (rc (sheafDef_13 T s J μ) hd) := by
    unfold sheafDef_19
    exact dif_pos hd
  rw [h1]
  unfold sheafDef_5
  rw [h]

private theorem eq_of_sheaf_lem_45 (hinv : SchemeSheafListStruct6.{u})
    (T : AuxNs6492.{u}) (rc : (S : AuxNs6492.{u}) → S.dim ≤ T.dim → S.AuxNs274)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (sheafDef_13 T s J μ).dim ≤ T.dim)
    (d : AuxNs3839 (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (h : sheafOptionDef s J μ (rc (sheafDef_13 T s J μ) hd) = some d) :
    sheafDef_19 hinv T rc s J μ = s.auxDef_279 d hinv := by
  have h1 : sheafDef_19 hinv T rc s J μ = sheafDef_5 hinv s J μ (rc (sheafDef_13 T s J μ) hd) := by
    unfold sheafDef_19
    exact dif_pos hd
  rw [h1]
  unfold sheafDef_5
  rw [h]

private def sheafDef_9 (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hdim : schemeDef_59 (s.obj s.length) ≤ T.dim)
    (aux_sym_5952 : (sheafDef_13 T s J μ).AuxNs91) :
    AuxNs3259 T g where
  scheme_fld_23 := s.obj s.length
  scheme_fld_5 := s'.obj s'.length
  aux_sym_1010 := s.proj s.length
  aux_sym_535 := s.proj s.length ≫ T.aux_sym_535
  ideal := J
  mult := μ
  boundary := s.boundary s.length
  left := c.auxDef_109
  top := s'.proj s'.length
  fld_2102 := rfl
  dim_le := hdim
  isPullback := by
    have h := c.aux_lem_13384
    rwa [eq_of_scheme_sheaf_lem_339, eq_of_scheme_sheaf_lem_339] at h
  valid := aux_sym_5952

private theorem nonempty_of_scheme_sheaf_lem_6 {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k₁)} {q : Y ⟶ Spec (CommRingCat.of k₂)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    (s : AuxNs3839 p I m E) (s' : AuxNs3839 q I' m' E')
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (K : (s'.obj s'.length).IdealSheafData) (ν : ℕ)
    (f : s'.obj s'.length ⟶ s.obj s.length)
    (σ : AuxNs4161 (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (σ' : AuxNs4161 (s'.proj s'.length ≫ q) K ν (s'.boundary s'.length))
    (d : AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (d' : AuxNs3839 (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length))
    (h_step_1963 : sheafOptionDef s J μ σ = some d) (h_step_47343 : sheafOptionDef s' K ν σ' = some d')
    (cc : AuxNs4672 f σ'.toAuxStruct71 σ.toAuxStruct71) :
    Nonempty (AuxNs4672 f d'.auxDef_203 d.auxDef_203) := by
  classical
  by_cases hm : (AuxNs3839.aux_decl_829 σ).AuxNs5738 (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length)
  · by_cases hm' : (AuxNs3839.aux_decl_829 σ').AuxNs5738 (s'.proj s'.length ≫ q)
        (s'.ideal s'.length) m' (s'.boundary s'.length)
    · have he : sheafOptionDef s J μ σ = some ((AuxNs3839.aux_decl_829 σ).schemeSheafListDef_44
          (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
        unfold sheafOptionDef
        exact dif_pos hm
      have aux_sym_7719 : sheafOptionDef s' K ν σ' = some ((AuxNs3839.aux_decl_829 σ').schemeSheafListDef_44
          (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length) hm') := by
        unfold sheafOptionDef
        exact dif_pos hm'
      have h_step_12493 := Option.some.inj (h_step_1963.symm.trans he)
      have hdd' := Option.some.inj (h_step_47343.symm.trans aux_sym_7719)
      subst h_step_12493
      subst hdd'
      exact ⟨AuxNs4672.toAuxStruct29 cc⟩
    · have hnone : sheafOptionDef s' K ν σ' = none := by
        unfold sheafOptionDef
        exact dif_neg hm'
      exact absurd (h_step_47343.symm.trans hnone) (Option.some_ne_none d')
  · have hnone : sheafOptionDef s J μ σ = none := by
      unfold sheafOptionDef
      exact dif_neg hm
    exact absurd (h_step_1963.symm.trans hnone) (Option.some_ne_none d)

theorem comap_nonempty_of_sheaf_lem (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A B : AuxNs588.{u}) (h_step_46299 : AuxNs3079 (fun d => d ≤ n) A B)
    (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (h_step_7343 : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_609 : T'.mult = T.mult) (h_step_4509 : T'.ideal = T.ideal.comap g)
    (h_step_9771 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_20852 : s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109)
    (h_step_49622 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.auxDef_109))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (aux_sym_5952 : (sheafDef_13 T s J μ).AuxNs91)
    (hJ' : (sheafDef_13 T' s' (J.comap c.auxDef_109) μ).AuxNs91)
    (h_step_26621 : ∀ x : ↥(s.obj s.length), aux_sym_9990 J x ≤ (μ : ℕ∞))
    (h_step_838 : ∀ (h : (sheafDef_13 T s J μ).dim ≤ T.dim)
      (h' : (sheafDef_13 T' s' (J.comap c.auxDef_109) μ).dim ≤ T'.dim),
      sheafOptionDef s J μ (aux_sym_8185 T A (sheafDef_13 T s J μ) h) = none ↔
        sheafOptionDef s' (J.comap c.auxDef_109) μ
          (aux_sym_8185 T' A (sheafDef_13 T' s' (J.comap c.auxDef_109) μ) h') = none) :
    Nonempty (AuxNs4672 g
      (sheafDef_19 hinv T' (aux_sym_8185 T' A) s' (J.comap c.auxDef_109) μ).auxDef_2183.toAuxStruct71
      (sheafDef_19 hinv T (aux_sym_8185 T A) s J μ).auxDef_2183.toAuxStruct71) := by
  classical
  have aux_sym_6613 := hG.fld_1983
  have h_step_30676 : schemeDef_59 (s.obj s.length) ≤ T.dim :=
    AuxNs4130.aux_le_lem_9393 aux_sym_6613 T hT s
  have h_step_30195 : schemeDef_59 (s'.obj s'.length) ≤ T'.dim :=
    AuxNs4130.aux_le_lem_9393 aux_sym_6613 T' hT' s'
  have h_step_9286 : schemeDef_59 (s'.obj s'.length) ≤ n := le_trans h_step_30195 h_step_302
  have hd : (sheafDef_13 T s J μ).dim ≤ T.dim := h_step_30676
  have hd' : (sheafDef_13 T' s' (J.comap c.auxDef_109) μ).dim ≤ T'.dim := h_step_30195
  have hiff := h_step_838 hd hd'
  cases hq : sheafOptionDef s J μ (aux_sym_8185 T A (sheafDef_13 T s J μ) hd) with
  | none =>
      have aux_sym_5010 : sheafOptionDef s' (J.comap c.auxDef_109) μ
          (aux_sym_8185 T' A (sheafDef_13 T' s' (J.comap c.auxDef_109) μ) hd') = none := hiff.mp hq
      rw [eq_of_sheaf_lem_39 hinv T (aux_sym_8185 T A) s J μ hd hq,
        eq_of_sheaf_lem_39 hinv T' (aux_sym_8185 T' A) s' (J.comap c.auxDef_109) μ hd' aux_sym_5010]
      exact ⟨c⟩
  | some d =>
      cases hq' : sheafOptionDef s' (J.comap c.auxDef_109) μ
          (aux_sym_8185 T' A (sheafDef_13 T' s' (J.comap c.auxDef_109) μ) hd') with
      | none => exact absurd (hq.symm.trans (hiff.mpr hq')) (Option.some_ne_none d)
      | some d' =>
          have h_step_39066 : AuxNs3978 c.auxDef_109
              (aux_sym_8185 T' A (sheafDef_13 T' s' (J.comap c.auxDef_109) μ) hd').toAuxStruct71
              (aux_sym_8185 T A (sheafDef_13 T s J μ) hd).toAuxStruct71 :=
            hbc.rule (sheafDef_9 T T' g s s' c J μ h_step_30676 aux_sym_5952) h_step_26621 (s'.boundary s'.length)
              h_step_49622.symm hJ' h_step_9286
          obtain ⟨cc⟩ := h_step_39066.nonempty_of_scheme_lem_2
          obtain ⟨e⟩ := nonempty_of_scheme_sheaf_lem_6 s s' J μ (J.comap c.auxDef_109) μ
            c.auxDef_109 (aux_sym_8185 T A (sheafDef_13 T s J μ) hd)
            (aux_sym_8185 T' A (sheafDef_13 T' s' (J.comap c.auxDef_109) μ) hd') d d' hq hq' cc
          rw [eq_of_sheaf_lem_45 hinv T (aux_sym_8185 T A) s J μ hd d hq,
            eq_of_sheaf_lem_45 hinv T' (aux_sym_8185 T' A) s' (J.comap c.auxDef_109) μ
              hd' d' hq']
          exact (of_scheme_sheaf_lem_152 g s d s' d' hinv c e).nonempty_of_scheme_lem_2

private theorem eq_of_scheme_lem_240 {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (a : ↥A) : (f ≫ g ≫ h).base a = h.base (g.base (f.base a)) := rfl

private noncomputable def schemeSheafListDef_13 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs3839 p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : AuxNs4161 (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (AuxNs3839.aux_decl_829 σ).AuxNs5738 (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  (AuxNs3839.aux_decl_829 σ).schemeSheafListDef_44 (s.proj s.length ≫ p) (s.ideal s.length) m
    (s.boundary s.length) hm

private theorem mem_of_sheaf_lem_5 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (aux_sym_5952 : (sheafDef_13 T s J μ).AuxNs91)
    (σ : AuxNs4161 (s.proj s.length ≫ T.aux_sym_535) J μ (s.boundary s.length))
    (j : ℕ) (hj : j ≤ σ.toAuxStruct71.length) (z : ↥(σ.toAuxStruct71.auxDef_136 j))
    (hz : z ∈ aux_sym_2398 (σ.ideal j) μ) :
    (σ.toAuxStruct71.aux_sym_535 j).base z ∈ aux_sym_2398 J μ := by
  have aux_sym_1515 : ∀ l ≤ σ.toAuxStruct71.length, ((sheafDef_13 T s J μ).aux_sym_217 σ l).AuxNs91 := by
    intro l hl
    exact hG.fld_1983.fld_2573 (sheafDef_13 T s J μ) aux_sym_5952 σ l hl
  have hsub := AuxNs4161.aux_subset_lem_132
    (aux_lem_12436 hG.fld_1983)
    (sheafDef_13 T s J μ) σ aux_sym_1515 μ le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.toAuxStruct71.aux_decl_44 (Nat.zero_le j)).base z ∈ aux_sym_2398 (σ.ideal 0) μ := hsub hz
  rw [σ.aux_sym_3230, hinv.aux_sym_2465 σ.toAuxStruct71.isoZero J μ] at h0
  have hcomp : (σ.toAuxStruct71.aux_sym_535 j).base z
      = (σ.toAuxStruct71.isoZero.hom).base ((σ.toAuxStruct71.aux_decl_44 (Nat.zero_le j)).base z) := by
    rw [AuxStruct71.aux_eq_lem_8889]
    simp
  rw [hcomp]
  exact h0

private theorem eq_of_sheaf_lem_59 (hG : AuxNs4678.{u})
    (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (aux_sym_5952 : (sheafDef_13 T s J μ).AuxNs91)
    (σ : AuxNs4161 (s.proj s.length ≫ T.aux_sym_535) J μ (s.boundary s.length))
    (hm : (AuxNs3839.aux_decl_829 σ).AuxNs5738 (s.proj s.length ≫ T.aux_sym_535)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (i : ℕ) (hi₀ : s.length ≤ i)
    (hi : i < (s.auxDef_279 (schemeSheafListDef_13 s J μ σ hm) hinv).length)
    (z : ↥((s.auxDef_279 (schemeSheafListDef_13 s J μ σ hm) hinv).obj i))
    (hz : z ∈ ((s.auxDef_279 (schemeSheafListDef_13 s J μ σ hm) hinv).center i).support) :
    ∃ x : ↥(s.obj s.length), x ∈ aux_sym_2398 J μ ∧
      ((s.auxDef_279 (schemeSheafListDef_13 s J μ σ hm) hinv).proj i).base z = (s.proj s.length).base x := by
  have hdl : (schemeSheafListDef_13 s J μ σ hm).length = σ.toAuxStruct71.length := rfl
  rw [AuxNs3839.aux_lem_27339, hdl] at hi
  have h_step_48809 : ∀ j : ℕ, (schemeSheafListDef_13 s J μ σ hm).proj j = σ.toAuxStruct71.aux_sym_535 j := by
    intro j
    refine Eq.trans (AuxNs3839.aux_eq_lem_14248 (schemeSheafListDef_13 s J μ σ hm) j) ?_
    exact AuxStruct155.eq_of_scheme_lem_412 σ.toAuxStruct71 j
  rcases Nat.eq_or_lt_of_le hi₀ with heq | hlt
  · subst heq
    have h_step_41279 : 0 < σ.toAuxStruct71.length := by omega
    have aux_sym_10234 : z ∈ ((s.auxDef_13977 (schemeSheafListDef_13 s J μ σ hm)).center s.length).support := hz
    rw [AuxNs3839.comap_lem_48 s (schemeSheafListDef_13 s J μ σ hm)] at aux_sym_10234
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21.1 aux_sym_10234
    have hz3 := AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21.1 hz2
    have h_step_10556 : (σ.toAuxStruct71.isoZero.inv).base
        ((eqToHom (AuxNs3839.aux_eq_lem_9702 s (schemeSheafListDef_13 s J μ σ hm)
          (le_refl s.length))).base z) ∈ aux_sym_2398 (σ.ideal 0) μ :=
      σ.fld_1330 0 h_step_41279 hz3
    have hx0 := mem_of_sheaf_lem_5 hG hinv T s J μ aux_sym_5952 σ 0 (Nat.zero_le _) _ h_step_10556
    refine ⟨(eqToHom (AuxNs3839.aux_eq_lem_9702 s (schemeSheafListDef_13 s J μ σ hm)
      (le_refl s.length))).base z, ?_, ?_⟩
    · rw [AuxStruct71.aux_eq_lem_621] at hx0
      have hcan : ∀ u : ↥(s.obj s.length),
          (σ.toAuxStruct71.isoZero.hom).base ((σ.toAuxStruct71.isoZero.inv).base u) = u := by
        intro u
        simp
      rwa [hcan] at hx0
    · rw [AuxNs3839.aux_eq_lem_6233,
        AuxNs3839.aux_eq_lem_1296 s (schemeSheafListDef_13 s J μ σ hm) (le_refl s.length)]
      exact AlgebraicGeometry.Scheme.Hom.comp_apply _ _ z
  · have h_step_16452 : i - s.length < σ.toAuxStruct71.length := by omega
    have aux_sym_10234 : z ∈ ((s.auxDef_13977 (schemeSheafListDef_13 s J μ σ         hm)).center i).support := hz
    rw [AuxNs3839.comap_lem_20 s (schemeSheafListDef_13                          s J μ σ hm) hlt] at aux_sym_10234
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21.1 aux_sym_10234
    have hz3 : ((eqToHom (AuxNs3839.aux_eq_lem_9295                   s (schemeSheafListDef_13 s J μ σ hm)
        hlt)).base z) ∈ aux_sym_2398 (σ.ideal (i - s.length))    μ :=
      σ.fld_1330 (i - s.length) h_step_16452 hz2
    have hx0 := mem_of_sheaf_lem_5 hG hinv T s J                       μ aux_sym_5952 σ (i - s.length)
      (le_of_lt h_step_16452) _ hz3
    refine ⟨_, hx0, ?_⟩
    rw [AuxNs3839.aux_eq_lem_6233,
      AuxNs3839.aux_lem_3197 s (schemeSheafListDef_13 s J                        μ σ hm) hlt, h_step_48809]
    exact eq_of_scheme_lem_240 _ _ _ z

private theorem ne_of_sheaf_comap_lem_4 (hG : AuxNs4678.{u})
    (hinv : SchemeSheafListStruct6.{u})
    (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme) (hT : T.AuxNs91)
    (n : ℕ) (A : AuxNs588.{u})
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (aux_sym_5952 : (sheafDef_13 T s J μ).AuxNs91)
    (hempty : aux_sym_2398 (J.comap c.auxDef_109) μ = ∅)
    (σ : AuxNs4161 (s.proj s.length ≫ T.aux_sym_535) J μ (s.boundary s.length))
    (hm : (AuxNs3839.aux_decl_829 σ).AuxNs5738 (s.proj s.length ≫ T.aux_sym_535)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (D : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hD : D = s.auxDef_279 (schemeSheafListDef_13 s J μ σ hm) hinv)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < D.length)
    (z : ↥(D.obj i)) (hz : z ∈ (D.center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((D.proj i).base z) := by
  subst hD
  obtain ⟨x, hx, h_step_23906⟩ :=
    eq_of_sheaf_lem_59 hG hinv T s J μ aux_sym_5952 σ hm i hi₀ hi z hz
  intro hcon
  rw [h_step_23906] at hcon
  have hsq : IsPullback c.auxDef_109 (s'.proj s'.length) (s.proj s.length) g := by
    have h := c.aux_lem_13384
    rwa [eq_of_scheme_sheaf_lem_339, eq_of_scheme_sheaf_lem_339] at h
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hsq x y hcon.symm
  have h_step_30676 := AuxNs4130.aux_le_lem_9393 hG.fld_1983 T hT s
  have h_step_18696 := AuxNs4130.aux_lem_20047 hG.fld_1983 T hT s
  have h_step_26621 : aux_sym_9990 (J.comap c.auxDef_109) w = aux_sym_9990 J (c.auxDef_109.base w) :=
    AuxNs3259.comap_eq_of_sheaf_lem_10 (AuxNs4672.auxDef_5428 g s s' c h_step_30676 h_step_18696) hT
      hbc.order J w
  have hmem : w ∈ aux_sym_2398 (J.comap c.auxDef_109) μ := by
    rw [iff_of_sheaf_lem_16, h_step_26621, hw]
    exact (iff_of_sheaf_lem_16 J μ x).1 hx
  rw [hempty] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

theorem ne_of_sheaf_comap_lem (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A B : AuxNs588.{u}) (h_step_46299 : AuxNs3079 (fun d => d ≤ n) A B)
    (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (h_step_8125 : T'.AuxNs91) (h_step_7343 : T.dim ≤ n) (h_step_22228 : T'.dim ≤ n)
    (h_step_609 : T'.mult = T.mult) (h_step_4509 : T'.ideal = T.ideal.comap g)
    (h_step_9771 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_20852 : s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109)
    (h_step_36530 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.auxDef_109))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (aux_sym_5952 : (sheafDef_13 T s J μ).AuxNs91)
    (hempty : aux_sym_2398 (J.comap c.auxDef_109) μ = ∅)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < (sheafDef_19 hinv T (aux_sym_8185 T A) s J μ).length)
    (z : ↥((sheafDef_19 hinv T (aux_sym_8185 T A) s J μ).obj i))
    (hz : z ∈ ((sheafDef_19 hinv T (aux_sym_8185 T A) s J μ).center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((sheafDef_19 hinv T (aux_sym_8185 T A) s J μ).proj i).base z := by
  classical
  by_cases hd : (sheafDef_13 T s J μ).dim ≤ T.dim
  · by_cases hm : (AuxNs3839.aux_decl_829 (sheafDef_3 T (aux_sym_8185 T A) s J μ hd)).AuxNs5738
        (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult (s.boundary s.length)
    · exact ne_of_sheaf_comap_lem_4 hG hinv T T' g hT n A hbc s s' c J μ aux_sym_5952 hempty
        (sheafDef_3 T (aux_sym_8185 T A) s J μ hd) hm (sheafDef_19 hinv T (aux_sym_8185 T A) s J μ)
        (of_sheaf_lem_4 hinv T (aux_sym_8185 T A) s J μ hd hm) i hi₀ hi z hz y
    · exfalso
      have hrs : sheafOptionDef s J μ (aux_sym_8185 T A (sheafDef_13 T s J μ) hd) = none := by
        unfold sheafOptionDef
        exact dif_neg hm
      have h1 : sheafDef_19 hinv T (aux_sym_8185 T A) s J μ
          = sheafDef_5 hinv s J μ (aux_sym_8185 T A (sheafDef_13 T s J μ) hd) := by
        unfold sheafDef_19
        exact dif_pos hd
      have he : sheafDef_19 hinv T (aux_sym_8185 T A) s J μ = s := by
        rw [h1]
        unfold sheafDef_5
        rw [hrs]
      rw [he] at hi
      omega
  · exfalso
    have he : sheafDef_19 hinv T (aux_sym_8185 T A) s J μ = s := by
      unfold sheafDef_19
      exact dif_neg hd
    rw [he] at hi
    omega

private theorem aux_sym_4829 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : (S : AuxNs6492.{u}) → S.dim ≤ T.dim → S.AuxNs274)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    sheafDef_19 hinv T rc s J μ = s ∨
      ∃ t : AuxNs3839 (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult
        (s.boundary s.length), sheafDef_19 hinv T rc s J μ = s.auxDef_279 t hinv := by
  unfold sheafDef_19
  by_cases hd : (sheafDef_13 T s J μ).dim ≤ T.dim
  · rw [dif_pos hd]
    unfold sheafDef_5
    cases h_step_1963 : sheafOptionDef s J μ (rc (sheafDef_13 T s J μ) hd) with
    | none => exact Or.inl rfl
    | some d => exact Or.inr ⟨d, rfl⟩
  · rw [dif_neg hd]
    exact Or.inl rfl

theorem nonempty_of_sheaf_comap_lem (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A B : AuxNs588.{u}) (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_53799 : s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109)
    (h_step_49622 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.auxDef_109))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (aux_sym_5952 : (sheafDef_13 T s J μ).AuxNs91)
    (hempty : aux_sym_2398 (J.comap c.auxDef_109) μ = ∅) :
    Nonempty (AuxNs4672 g s'.auxDef_2183.toAuxStruct71
      (sheafDef_19 hinv T (aux_sym_8185 T A) s J μ).auxDef_2183.toAuxStruct71) := by
  rcases aux_sym_4829 hinv T (aux_sym_8185 T A) s J μ with heq | ⟨t, heq⟩
  · rw [heq]
    exact ⟨c⟩
  · have h_step_43945 := ne_of_sheaf_comap_lem hG hinv n A B hspec T T' g hT hT' hdim
      h_step_302 h_step_5457 h_step_30888 h_step_19076 hbc s s' c h_step_53799 h_step_49622 J μ aux_sym_5952 hempty
    have h_step_9756 : (s.auxDef_279 t hinv).toAuxStruct155
        = s.toAuxStruct155.auxDef_279 t.toAuxStruct155 := by
      rw [AuxNs3839.aux_eq_lem_3438]
      rfl
    have hseq : (s.auxDef_279 t hinv).auxDef_2183.toAuxStruct71
        = (s.toAuxStruct155.auxDef_279 t.toAuxStruct155).auxDef_203 :=
      congrArg (fun D : AuxStruct155 T.scheme => D.auxDef_203) h_step_9756
    have h0 : ∀ i : ℕ, s.length ≤ i → i < (s.auxDef_279 t hinv).length →
        ∀ z : ↥((s.auxDef_279 t hinv).obj i), z ∈ ((s.auxDef_279 t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.auxDef_279 t hinv).proj i).base z := by
      rw [← heq]
      exact h_step_43945
    have h_step_51736 : ∀ i : ℕ, s.length ≤ i → i < s.length + t.length →
        ∀ z : ↥((s.auxDef_279 t hinv).obj i), z ∈ ((s.auxDef_279 t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.auxDef_279 t hinv).proj i).base z := by
      intro i aux_sym_8999 hi
      refine h0 i aux_sym_8999 ?_
      rw [AuxNs3839.aux_lem_27339]
      exact hi
    have h_step_23906 : ∀ i : ℕ,
        (s.auxDef_279 t hinv).toAuxStruct155.proj i = (s.auxDef_279 t hinv).proj i := by
      intro i
      rw [AuxNs3839.aux_eq_lem_14248]
      exact (AuxStruct155.aux_eq_lem_9420 (s.auxDef_279 t hinv).toAuxStruct155 i).symm
    have key : ∀ i : ℕ, s.toAuxStruct155.length ≤ i →
        i < s.toAuxStruct155.length + t.toAuxStruct155.length →
        ∀ z : ↥((s.toAuxStruct155.auxDef_279 t.toAuxStruct155).obj i),
          z ∈ ((s.toAuxStruct155.auxDef_279 t.toAuxStruct155).center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((s.toAuxStruct155.auxDef_279 t.toAuxStruct155).proj i).base z := by
      rw [← h_step_9756]
      intro i aux_sym_8999 hi z hz y
      rw [h_step_23906 i]
      exact h_step_51736 i aux_sym_8999 hi z hz y
    rw [heq, hseq]
    exact AuxNs4672.nonempty_of_scheme_lem_5 g s'.toAuxStruct155 s.toAuxStruct155
      t.toAuxStruct155 c key

theorem nonempty_of_comap_lem (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A B : AuxNs588.{u}) (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_53799 : s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109)
    (h_step_49622 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.auxDef_109))
    (hcont : auxDef_10548 T s) (hcont' : auxDef_10548 T' s')
    (h_step_11102 : auxDef_8301 T' s' = auxDef_8301 T s)
    (h_step_838 : ∀ (h : (sheafDef_13 T s (sheafDef_22 T s) (auxDef_8301 T s)).dim ≤ T.dim)
      (h' : (sheafDef_13 T' s' ((sheafDef_22 T s).comap c.auxDef_109)
        (auxDef_8301 T s)).dim ≤ T'.dim),
      sheafOptionDef s (sheafDef_22 T s) (auxDef_8301 T s)
          (aux_sym_8185 T A (sheafDef_13 T s (sheafDef_22 T s) (auxDef_8301 T s)) h) = none ↔
        sheafOptionDef s' ((sheafDef_22 T s).comap c.auxDef_109) (auxDef_8301 T s)
          (aux_sym_8185 T' A
            (sheafDef_13 T' s' ((sheafDef_22 T s).comap c.auxDef_109) (auxDef_8301 T s)) h')
          = none) :
    Nonempty (AuxNs4672 g
      (auxDef_12498 hinv T' (aux_sym_8185 T' A) s').auxDef_2183.toAuxStruct71
      (auxDef_12498 hinv T (aux_sym_8185 T A) s).auxDef_2183.toAuxStruct71) := by
  have hNM : sheafDef_22 T' s' = (sheafDef_22 T s).comap c.auxDef_109 :=
    comap_eq_lem_46 hG hinv n A T T' g hT hT' hdim h_step_302 h_step_5457 h_step_30888
      h_step_19076 hbc s s' c h_step_53799 h_step_49622
  have aux_sym_5952 : (sheafDef_13 T s (sheafDef_22 T s) (auxDef_8301 T s)).AuxNs91 :=
    aux_lem_18368 hG hT s hcont
  have hJ' : (sheafDef_13 T' s' (sheafDef_22 T' s') (auxDef_8301 T' s')).AuxNs91 :=
    aux_lem_18368 hG hT' s' hcont'
  rw [hNM, h_step_11102] at hJ'
  have h_step_26621 : ∀ x : ↥(s.obj s.length),
      aux_sym_9990 (sheafDef_22 T s) x ≤ ((auxDef_8301 T s : ℕ) : ℕ∞) :=
    fun x => aux_le_lem_4815 hG hT s x
  have key := comap_nonempty_of_sheaf_lem hG hinv n A B hspec T T' g hT hT' hdim h_step_302
    h_step_5457 h_step_30888 h_step_19076 hbc s s' c h_step_53799 h_step_49622 (sheafDef_22 T s) (auxDef_8301 T s)
    aux_sym_5952 hJ' h_step_26621 h_step_838
  have hL : auxDef_12498 hinv T (aux_sym_8185 T A) s
      = sheafDef_19 hinv T (aux_sym_8185 T A) s (sheafDef_22 T s) (auxDef_8301 T s) := rfl
  have hU : auxDef_12498 hinv T' (aux_sym_8185 T' A) s'
      = sheafDef_19 hinv T' (aux_sym_8185 T' A) s' (sheafDef_22 T' s') (auxDef_8301 T' s') := rfl
  rw [hNM, h_step_11102] at hU
  rw [hL, hU]
  exact key

private theorem eq_of_sheaf_lem_33 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : (S : AuxNs6492.{u}) → S.dim ≤ T.dim → S.AuxNs274)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν) :
    sheafDef_19 hinv T rc s J μ = sheafDef_19 hinv T rc s K ν := by
  subst hJK
  subst hμν
  rfl

private theorem of_sheaf_lem_33 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : (sheafDef_13 T s J μ).AuxNs91) : (sheafDef_13 T s K ν).AuxNs91 := by
  subst hJK
  subst hμν
  exact h

theorem nonempty_of_comap_lem_2 (hG : AuxNs4678.{u}) (hinv : SchemeSheafListStruct6.{u})
    (n : ℕ) (A B : AuxNs588.{u}) (hspec : AuxNs3079 (fun d => d ≤ n) A B)
    (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_53799 : s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109)
    (h_step_49622 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.auxDef_109))
    (hcont : auxDef_5721 T s) (hcont' : auxDef_5721 T' s')
    (h_step_11102 : aux_sym_8295 T' s' = aux_sym_8295 T s)
    (h_step_838 : ∀ (h : (sheafDef_13 T s (sheafDef_14 T s)
        (T.mult * aux_sym_8295 T s)).dim ≤ T.dim)
      (h' : (sheafDef_13 T' s' ((sheafDef_14 T s).comap c.auxDef_109)
        (T.mult * aux_sym_8295 T s)).dim ≤ T'.dim),
      sheafOptionDef s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)
          (aux_sym_8185 T A
            (sheafDef_13 T s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)) h) = none ↔
        sheafOptionDef s' ((sheafDef_14 T s).comap c.auxDef_109) (T.mult * aux_sym_8295 T s)
          (aux_sym_8185 T' A
            (sheafDef_13 T' s' ((sheafDef_14 T s).comap c.auxDef_109)
              (T.mult * aux_sym_8295 T s)) h') = none) :
    Nonempty (AuxNs4672 g
      (auxDef_3090 hinv T' (aux_sym_8185 T' A) s').auxDef_2183.toAuxStruct71
      (auxDef_3090 hinv T (aux_sym_8185 T A) s).auxDef_2183.toAuxStruct71) := by
  have h_step_20970 : sheafDef_14 T' s' = (sheafDef_14 T s).comap c.auxDef_109 :=
    comap_eq_lem_37 hG hinv n A T T' g hT hT' hdim h_step_302 h_step_5457 h_step_30888
      h_step_19076 hbc s s' c h_step_53799 h_step_49622 h_step_11102
  have h_step_53620 : T'.mult * aux_sym_8295 T' s' = T.mult * aux_sym_8295 T s := by
    rw [h_step_11102, h_step_5457]
  have aux_sym_5952 : (sheafDef_13 T s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)).AuxNs91 :=
    aux_lem_32093 hG hT s hcont
  have h_step_51567 : (sheafDef_13 T' s' (sheafDef_14 T' s') (T'.mult * aux_sym_8295 T' s')).AuxNs91 :=
    aux_lem_32093 hG hT' s' hcont'
  have hJ' : (sheafDef_13 T' s' ((sheafDef_14 T s).comap c.auxDef_109)
      (T.mult * aux_sym_8295 T s)).AuxNs91 :=
    of_sheaf_lem_33 T' s' (sheafDef_14 T' s')
      ((sheafDef_14 T s).comap c.auxDef_109) (T'.mult * aux_sym_8295 T' s')
      (T.mult * aux_sym_8295 T s) h_step_20970 h_step_53620 h_step_51567
  have h_step_26621 := aux_le_lem_7867 hG hT s hcont
  have hA : auxDef_3090 hinv T (aux_sym_8185 T A) s
      = sheafDef_19 hinv T (aux_sym_8185 T A) s (sheafDef_14 T s) (T.mult * aux_sym_8295 T s) := rfl
  have hB0 : auxDef_3090 hinv T' (aux_sym_8185 T' A) s'
      = sheafDef_19 hinv T' (aux_sym_8185 T' A) s' (sheafDef_14 T' s')
        (T'.mult * aux_sym_8295 T' s') := rfl
  have hB : auxDef_3090 hinv T' (aux_sym_8185 T' A) s'
      = sheafDef_19 hinv T' (aux_sym_8185 T' A) s' ((sheafDef_14 T s).comap c.auxDef_109)
        (T.mult * aux_sym_8295 T s) :=
    hB0.trans
      (eq_of_sheaf_lem_33 hinv T' (aux_sym_8185 T' A) s' (sheafDef_14 T' s')
        ((sheafDef_14 T s).comap c.auxDef_109) (T'.mult * aux_sym_8295 T' s')
        (T.mult * aux_sym_8295 T s) h_step_20970 h_step_53620)
  rw [hA, hB]
  exact comap_nonempty_of_sheaf_lem hG hinv n A B hspec T T' g hT hT' hdim h_step_302 h_step_5457
    h_step_30888 h_step_19076 hbc s s' c h_step_53799 h_step_49622 (sheafDef_14 T s) (T.mult * aux_sym_8295 T s)
    aux_sym_5952 hJ' h_step_26621 h_step_838

theorem comap_eq_lem_52 (hG : AuxNs4678.{u})
    (hinv : SchemeSheafListStruct6.{u}) (n : ℕ) (A : AuxNs588.{u})
    (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_53799 : s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109)
    (h_step_49622 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.auxDef_109))
    (hlt : auxDef_8301 T' s' < auxDef_8301 T s) :
    aux_sym_2398 ((sheafDef_22 T s).comap c.auxDef_109) (auxDef_8301 T s) = ∅ := by
  have hNM : sheafDef_22 T' s' = (sheafDef_22 T s).comap c.auxDef_109 :=
    comap_eq_lem_46 hG hinv n A T T' g hT hT' hdim h_step_302 h_step_5457 h_step_30888
      h_step_19076 hbc s s' c h_step_53799 h_step_49622
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (iff_of_sheaf_lem_16 ((sheafDef_22 T s).comap c.auxDef_109) (auxDef_8301 T s) y).1 hy
  rw [← hNM] at hy'
  have hle : aux_sym_9990 (sheafDef_22 T' s') y ≤ ((auxDef_8301 T' s' : ℕ) : ℕ∞) :=
    aux_le_lem_4815 hG hT' s' y
  have hcast : ((auxDef_8301 T s : ℕ) : ℕ∞) ≤ ((auxDef_8301 T' s' : ℕ) : ℕ∞) := hy'.trans hle
  have aux_sym_1276 : auxDef_8301 T s ≤ auxDef_8301 T' s' := by exact_mod_cast hcast
  exact absurd aux_sym_1276 (not_le.mpr hlt)

private theorem aux_le_lem_4627 (m p : ℕ) (hp : 1 ≤ p) (a : ℕ∞)
    (h : ((m * p : ℕ) : ℕ∞) ≤ ((p : ℕ) : ℕ∞) * a) : ((m : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact le_top
  · obtain ⟨a₀, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have h' : m * p ≤ p * a₀ := by exact_mod_cast h
    have h'' : p * m ≤ p * a₀ := by
      rw [Nat.mul_comm p m]
      exact h'
    have hle : m ≤ a₀ := Nat.le_of_mul_le_mul_left h'' (by omega)
    exact_mod_cast hle

theorem comap_eq_lem_33 (hG : AuxNs4678.{u})
    (hinv : SchemeSheafListStruct6.{u}) (n : ℕ) (A : AuxNs588.{u})
    (T T' : AuxNs6492.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.AuxNs91) (hT' : T'.AuxNs91) (hdim : T.dim ≤ n) (h_step_302 : T'.dim ≤ n)
    (h_step_5457 : T'.mult = T.mult) (h_step_30888 : T'.ideal = T.ideal.comap g)
    (h_step_19076 : AuxNs6492.AuxNs1775 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct10 hinv A n T g T'.base T'.aux_sym_535)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (s' : AuxNs3839 T'.aux_sym_535 T'.ideal T'.mult T'.boundary)
    (c : AuxNs4672 g s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_53799 : s'.ideal s'.length = (s.ideal s.length).comap c.auxDef_109)
    (h_step_49622 : AuxNs6492.AuxNs1775 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.auxDef_109))
    (hlt : aux_sym_8295 T' s' < aux_sym_8295 T s) :
    aux_sym_2398 ((sheafDef_14 T s).comap c.auxDef_109) (T.mult * aux_sym_8295 T s) = ∅ := by
  have aux_sym_6613 := hG.fld_1983
  have h_step_46424 := AuxNs4130.aux_lem_20047 aux_sym_6613 T' hT' s'
  have hchar : CharZero T'.base := h_step_46424.charZero
  have hsmooth : AlgebraicGeometry.Smooth (s'.proj s'.length ≫ T'.aux_sym_535) := h_step_46424.smooth
  have hm1 : 1 ≤ T.mult := hT.one_le_mult
  have hp1 : 1 ≤ aux_sym_8295 T s := by omega
  have hNM : sheafDef_22 T' s' = (sheafDef_22 T s).comap c.auxDef_109 :=
    comap_eq_lem_46 hG hinv n A T T' g hT hT' hdim h_step_302 h_step_5457 h_step_30888
      h_step_19076 hbc s s' c h_step_53799 h_step_49622
  have h_step_44540 : (sheafDef_14 T s).comap c.auxDef_109
      = sheafDef_22 T' s' ^ T.mult ⊔ s'.ideal s'.length ^ aux_sym_8295 T s := by
    unfold sheafDef_14
    rw [hNM, h_step_53799]
    exact comap_eq_of_scheme_sheaf_lem_15 c.auxDef_109 (sheafDef_22 T s) (s.ideal s.length) T.mult
      (aux_sym_8295 T s)
  rw [h_step_44540]
  refine Set.eq_empty_of_subset_empty ?_
  intro x hx
  exfalso
  have hx0 : ((T.mult * aux_sym_8295 T s : ℕ) : ℕ∞)
      ≤ aux_sym_9990 (sheafDef_22 T' s' ^ T.mult ⊔ s'.ideal s'.length ^ aux_sym_8295 T s) x :=
    (iff_of_sheaf_lem_16 _ _ _).1 hx
  have hsup : aux_sym_9990 (sheafDef_22 T' s' ^ T.mult ⊔ s'.ideal s'.length ^ aux_sym_8295 T s) x
      = min (aux_sym_9990 (sheafDef_22 T' s' ^ T.mult) x)
        (aux_sym_9990 (s'.ideal s'.length ^ aux_sym_8295 T s) x) :=
    eq_of_sheaf_lem_55 _ _ x
  have aux_sym_2099 := le_trans hx0 (le_of_eq hsup)
  have h_step_14239 : ((T.mult * aux_sym_8295 T s : ℕ) : ℕ∞)
      ≤ aux_sym_9990 (sheafDef_22 T' s' ^ T.mult) x := le_trans aux_sym_2099 (min_le_left _ _)
  have hxI : ((T.mult * aux_sym_8295 T s : ℕ) : ℕ∞)
      ≤ aux_sym_9990 (s'.ideal s'.length ^ aux_sym_8295 T s) x := le_trans aux_sym_2099 (min_le_right _ _)
  have h_step_53209 : aux_sym_9990 (s'.ideal s'.length ^ aux_sym_8295 T s) x
      = ((aux_sym_8295 T s : ℕ) : ℕ∞) * aux_sym_9990 (s'.ideal s'.length) x :=
    eq_of_scheme_sheaf_lem_332 T'.base (s'.proj s'.length ≫ T'.aux_sym_535) (s'.ideal s'.length)
      (aux_sym_8295 T s) x
  have h_step_42945 : aux_sym_9990 (sheafDef_22 T' s' ^ T.mult) x
      = ((T.mult : ℕ) : ℕ∞) * aux_sym_9990 (sheafDef_22 T' s') x :=
    eq_of_scheme_sheaf_lem_332 T'.base (s'.proj s'.length ≫ T'.aux_sym_535) (sheafDef_22 T' s') T.mult x
  have hA : ((T.mult : ℕ) : ℕ∞) ≤ aux_sym_9990 (s'.ideal s'.length) x :=
    aux_le_lem_4627 T.mult (aux_sym_8295 T s) hp1 (aux_sym_9990 (s'.ideal s'.length) x)
      (le_trans hxI (le_of_eq h_step_53209))
  have h_step_30429 : ((T'.mult : ℕ) : ℕ∞) = ((T.mult : ℕ) : ℕ∞) := by rw [h_step_5457]
  have hmem : x ∈ aux_sym_2398 (s'.ideal s'.length) T'.mult :=
    (iff_of_sheaf_lem_16 _ _ _).2 (h_step_30429.trans_le hA)
  have hb := aux_le_lem_9690 hG hT' s' x hmem
  have h_step_15850 : ((T.mult * aux_sym_8295 T s : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * aux_sym_9990 (sheafDef_22 T' s') x :=
    le_trans h_step_14239 (le_of_eq h_step_42945)
  have h_step_54657 : ((aux_sym_8295 T s * T.mult : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * aux_sym_9990 (sheafDef_22 T' s') x := by
    rw [Nat.mul_comm (aux_sym_8295 T s) T.mult]
    exact h_step_15850
  have hC : ((aux_sym_8295 T s : ℕ) : ℕ∞) ≤ aux_sym_9990 (sheafDef_22 T' s') x :=
    aux_le_lem_4627 (aux_sym_8295 T s) T.mult hm1 (aux_sym_9990 (sheafDef_22 T' s') x) h_step_54657
  have hfin : ((aux_sym_8295 T s : ℕ) : ℕ∞) ≤ ((aux_sym_8295 T' s' : ℕ) : ℕ∞) := le_trans hC hb
  have aux_sym_1276 : aux_sym_8295 T s ≤ aux_sym_8295 T' s' := by exact_mod_cast hfin
  omega

end AuxNs6572

end
