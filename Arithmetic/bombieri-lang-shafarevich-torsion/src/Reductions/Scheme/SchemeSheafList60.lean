import Mathlib
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def auxDef_11939 : WithBot ℕ∞ → ℕ
  | ⊥ => 0
  | (n : ℕ∞) => n.toNat + 1

theorem aux_eq_zero_lem_1136 : auxDef_11939 ⊥ = 0 := rfl

theorem aux_eq_lem_8081 (n : ℕ∞) : auxDef_11939 (n : WithBot ℕ∞) = n.toNat + 1 := rfl

def schemeDef_59 (X : Scheme.{u}) : ℕ := auxDef_11939 (topologicalKrullDim ↥X)

theorem eq_of_scheme_lem_418 (X : Scheme.{u}) : schemeDef_59 X = auxDef_11939 (topologicalKrullDim ↥X) := rfl

theorem le_of_scheme_lem_4 (X Y : Scheme.{u})
    (h : topologicalKrullDim ↥X ≤ topologicalKrullDim ↥Y)
    (hY : topologicalKrullDim ↥Y < ⊤) :
    schemeDef_59 X ≤ schemeDef_59 Y := by
  rcases eq_or_ne (topologicalKrullDim ↥X) ⊥ with hX | hX
  · simp [eq_of_scheme_lem_418, hX, aux_eq_zero_lem_1136]
  · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hX
    have h_step_32150 : topologicalKrullDim ↥Y ≠ ⊥ := by
      intro aux_sym_989
      rw [aux_sym_989, le_bot_iff] at h
      exact hX h
    obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp h_step_32150
    have hab : a ≤ b := by
      rw [← ha, ← hb] at h
      exact_mod_cast h
    have h_step_26699 : b ≠ ⊤ := by
      intro hbt
      rw [← hb, hbt] at hY
      exact lt_irrefl _ hY
    have h_step_51447 : a ≠ ⊤ := by
      intro hat
      rw [hat, top_le_iff] at hab
      exact h_step_26699 hab
    have hle : a.toNat ≤ b.toNat := by
      lift a to ℕ using h_step_51447
      lift b to ℕ using h_step_26699
      simpa using hab
    rw [eq_of_scheme_lem_418 X, eq_of_scheme_lem_418 Y, ← ha, ← hb, aux_eq_lem_8081, aux_eq_lem_8081]
    omega

structure AuxNs6492 : Type (u + 1) where
  base : Type u
  [instField : Field base]
  scheme : Scheme.{u}
  aux_sym_535 : scheme ⟶ Spec (CommRingCat.of base)
  ideal : scheme.IdealSheafData
  mult : ℕ
  boundary : List scheme.IdealSheafData

attribute [instance] AuxNs6492.instField

theorem AuxNs6492.aux_lem_77 {k : Type u} [h_step_13350 : Field k] (X : Scheme.{u}) (m : ℕ)
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData}
    {E E' : List X.IdealSheafData} (hp : p = p') (hI : I = I') (hE : E = E') :
    @AuxNs6492.mk k h_step_13350 X p I m E = @AuxNs6492.mk k h_step_13350 X p' I' m E' := by
  subst hp
  subst hI
  subst hE
  rfl

abbrev AuxNs6492.dim (T : AuxNs6492.{u}) : ℕ := schemeDef_59 T.scheme

theorem AuxNs6492.aux_lem_552 (T : AuxNs6492.{u}) : T.dim = schemeDef_59 T.scheme := rfl

structure AuxNs6492.AuxNs91 (T : AuxNs6492.{u}) : Prop where
  charZero : CharZero T.base
  fld_2769 : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535
  fld_1223 : AuxNs2963 T.ideal
  one_le_mult : 1 ≤ T.mult
  fld_16 : AlgebraicGeometry.QuasiCompact T.aux_sym_535
  smooth : AlgebraicGeometry.Smooth T.aux_sym_535
  aux_sym_2968 : AuxNs918 T.aux_sym_535 T.boundary

theorem AuxNs6492.AuxNs91.aux_lem_24364 {T : AuxNs6492.{u}} (h : T.AuxNs91) :
    CharZero T.base := h.charZero

theorem AuxNs6492.AuxNs91.aux_lem_11369 {T : AuxNs6492.{u}} (h : T.AuxNs91) :
    AlgebraicGeometry.Smooth T.aux_sym_535 := h.smooth

theorem AuxNs6492.AuxNs91.aux_lem_3739 {T : AuxNs6492.{u}} (h : T.AuxNs91) :
    AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := h.fld_2769

theorem AuxNs6492.AuxNs91.aux_lem_23935 {T : AuxNs6492.{u}} (h : T.AuxNs91) :
    AlgebraicGeometry.QuasiCompact T.aux_sym_535 := h.fld_16

theorem AuxNs6492.AuxNs91.aux_lem_5704 {T : AuxNs6492.{u}} (h : T.AuxNs91) :
    AuxNs2963 T.ideal := h.fld_1223

theorem AuxNs6492.AuxNs91.aux_lem_2149 {T : AuxNs6492.{u}} (h : T.AuxNs91) :
    AuxNs918 T.aux_sym_535 T.boundary := h.aux_sym_2968

theorem AuxNs6492.AuxNs91.aux_le_lem_7056 {T : AuxNs6492.{u}} (h : T.AuxNs91) :
    1 ≤ T.mult := h.one_le_mult

structure AuxNs4161 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends AuxStruct71 X where
  ideal : ∀ i : ℕ, (toAuxStruct71.auxDef_136 i).IdealSheafData
  boundary : ∀ i : ℕ, List (toAuxStruct71.auxDef_136 i).IdealSheafData
  aux_sym_3230 : ideal 0 = I.comap toAuxStruct71.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap toAuxStruct71.isoZero.hom)
  aux_sym_4760 : ∀ i, i < toAuxStruct71.length →
    AlgebraicGeometry.Smooth
      ((toAuxStruct71.center i).subschemeι ≫ toAuxStruct71.aux_sym_535 i ≫ p)
  aux_sym_2162 : ∀ i, i < toAuxStruct71.length →
    AuxNs3933 (toAuxStruct71.aux_sym_535 i ≫ p) (toAuxStruct71.center i) (boundary i)
  fld_1330 : ∀ i, i < toAuxStruct71.length →
    ((toAuxStruct71.center i).support : Set ↥(toAuxStruct71.auxDef_136 i)) ⊆ aux_sym_2398 (ideal i) m
  fld_2193 : ∀ i, i < toAuxStruct71.length →
    schemeSheafComapDef_21 (toAuxStruct71.aux_sym_1013 i) (toAuxStruct71.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (toAuxStruct71.aux_sym_1013 i)
  fld_44 : ∀ i, i < toAuxStruct71.length →
    boundary (i + 1) =
      (boundary i).map (schemeSheafDef_9 (toAuxStruct71.aux_sym_1013 i) (toAuxStruct71.center i)) ++
        [schemeSheafComapDef_21 (toAuxStruct71.aux_sym_1013 i) (toAuxStruct71.center i)]

namespace AuxNs4161

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def schemeDef_142 (s : AuxNs4161 p I m E) (i : ℕ) :
    s.toAuxStruct71.auxDef_136 i ⟶ Spec (CommRingCat.of k) :=
  s.toAuxStruct71.aux_sym_535 i ≫ p

theorem aux_eq_lem_10800 (s : AuxNs4161 p I m E) (i : ℕ) :
    s.schemeDef_142 i = s.toAuxStruct71.aux_sym_535 i ≫ p := rfl

def aux_decl_737 (s : AuxNs4161 p I m E) (i : ℕ) :
    (s.toAuxStruct71.auxDef_136 (i + 1)).IdealSheafData :=
  schemeSheafComapDef_21 (s.toAuxStruct71.aux_sym_1013 i) (s.toAuxStruct71.center i)

theorem comap_eq_lem_22 (s : AuxNs4161 p I m E) (i : ℕ) :
    s.aux_decl_737 i = (s.toAuxStruct71.center i).comap (s.toAuxStruct71.aux_sym_1013 i) := rfl

def sheafDef_6 (s : AuxNs4161 p I m E) :
    (s.toAuxStruct71.auxDef_136 s.toAuxStruct71.length).IdealSheafData :=
  s.ideal s.toAuxStruct71.length

theorem aux_eq_lem_7390 (s : AuxNs4161 p I m E) :
    s.sheafDef_6 = s.ideal s.toAuxStruct71.length := rfl

def sheafListDef_15 (s : AuxNs4161 p I m E) :
    List (s.toAuxStruct71.auxDef_136 s.toAuxStruct71.length).IdealSheafData :=
  s.boundary s.toAuxStruct71.length

theorem aux_eq_lem_12652 (s : AuxNs4161 p I m E) :
    s.sheafListDef_15 = s.boundary s.toAuxStruct71.length := rfl

def auxDef_11702 (s : AuxNs4161 p I m E) : Prop :=
  aux_sym_2398 s.sheafDef_6 m = ∅

theorem aux_iff_lem_1403 (s : AuxNs4161 p I m E) :
    s.auxDef_11702 ↔ aux_sym_2398 s.sheafDef_6 m = ∅ := Iff.rfl

end AuxNs4161

def schemeDef_66 (X : Scheme.{u}) : AuxStruct71 X where
  length := 0
  aux_sym_8097 := (CategoryTheory.Functor.const ℕᵒᵖ).obj X
  isoZero := Iso.refl X
  center := fun _ => ⊥
  fld_1324 := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem eq_zero_of_scheme_lem (X : Scheme.{u}) : (schemeDef_66 X).length = 0 := rfl

def schemeSheafListDef_2 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : AuxNs4161 p I m E where
  toAuxStruct71 := schemeDef_66 X
  ideal := fun _ => I.comap (schemeDef_66 X).isoZero.hom
  boundary := fun _ => E.map (fun D => D.comap (schemeDef_66 X).isoZero.hom)
  aux_sym_3230 := rfl
  boundary_zero := rfl
  aux_sym_4760 := fun i hi => absurd hi (Nat.not_lt_zero i)
  aux_sym_2162 := fun i hi => absurd hi (Nat.not_lt_zero i)
  fld_1330 := fun i hi => absurd hi (Nat.not_lt_zero i)
  fld_2193 := fun i hi => absurd hi (Nat.not_lt_zero i)
  fld_44 := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem eq_zero_of_scheme_sheaf_lem_3 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (schemeSheafListDef_2 p I m E).toAuxStruct71.length = 0 := rfl

abbrev AuxNs6492.AuxNs274 (T : AuxNs6492.{u}) : Type (u + 1) :=
  AuxNs4161 T.aux_sym_535 T.ideal T.mult T.boundary

def AuxNs588 : Type (u + 1) := ∀ T : AuxNs6492.{u}, T.AuxNs274

theorem AuxNs588.aux_lem_21527 (L : AuxNs588.{u})
    {T T' : AuxNs6492.{u}} (h : T = T') :
    HEq (L T).toAuxStruct71 (L T').toAuxStruct71 := by
  subst h; rfl

def auxDef_8842 : AuxNs588.{u} :=
  fun (T : AuxNs6492.{u}) => schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary

structure AuxStruct195 : Type (u + 1) where
  fld_2703 : AuxNs588.{u}
  fld_636 : AuxNs588.{u}

def auxDef_4490 : AuxStruct195.{u} where
  fld_2703 := auxDef_8842
  fld_636 := auxDef_8842

section h_step_51457

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def sheafDef_4 (s : AuxNs4161 p I m E) : Prop :=
  ∀ i, i < s.toAuxStruct71.length → ∀ J : (s.toAuxStruct71.auxDef_136 i).IdealSheafData,
    ((s.toAuxStruct71.center i).support : Set ↥(s.toAuxStruct71.auxDef_136 i)) ⊆
        (J.support : Set ↥(s.toAuxStruct71.auxDef_136 i)) →
      J ≤ s.toAuxStruct71.center i

theorem comap_eq_lem_42 (s : AuxNs4161 p I m E) :
    s.ideal 0 = I.comap (s.toAuxStruct71.aux_sym_535 0) := by
  rw [s.aux_sym_3230, s.toAuxStruct71.aux_eq_lem_621]

theorem comap_eq_lem (s : AuxNs4161 p I m E) :
    s.boundary 0 = E.map (fun D => D.comap (s.toAuxStruct71.aux_sym_535 0)) := by
  rw [s.boundary_zero, s.toAuxStruct71.aux_eq_lem_621]

theorem comap_lem_52 (s : AuxNs4161 p I 1 E) (i : ℕ)
    (h : i < s.toAuxStruct71.length) :
    schemeSheafComapDef_21 (s.toAuxStruct71.aux_sym_1013 i) (s.toAuxStruct71.center i) * s.ideal (i + 1) =
      (s.ideal i).comap (s.toAuxStruct71.aux_sym_1013 i) := by
  have hs := s.fld_2193 i h
  rwa [pow_one] at hs

theorem aux_lem_13813 (s : AuxNs4161 p I 1 E)
    (hmax : sheafDef_4 s) (i : ℕ) (h : i < s.toAuxStruct71.length) :
    schemeSheafDef_19 (s.ideal i) (s.toAuxStruct71.center i) := by
  rw [iff_of_scheme_sheaf_lem_14]
  refine hmax i h (s.ideal i) ?_
  intro x hx
  have hx' := s.fld_1330 i h hx
  rw [iff_of_sheaf_lem_5] at hx'
  exact hx'

def AuxNs4161.auxDef_2183 (s : AuxNs4161 p I 1 E) (hmax : sheafDef_4 s) :
    AuxNs1599 p I E where
  toAuxStruct71 := s.toAuxStruct71
  ideal := s.ideal
  boundary := s.boundary
  aux_sym_3230 := comap_eq_lem_42 s
  boundary_zero := comap_eq_lem s
  aux_sym_4760 := s.aux_sym_4760
  aux_sym_2162 := s.aux_sym_2162
  fld_1781 := fun i h => aux_lem_13813 s hmax i h
  fld_2193 := fun i h => comap_lem_52 s i h
  fld_44 := s.fld_44

@[simp]
theorem AuxNs4161.aux_eq_lem_1731 (s : AuxNs4161 p I 1 E)
    (hmax : sheafDef_4 s) :
    (s.auxDef_2183 hmax).toAuxStruct71 = s.toAuxStruct71 := rfl

@[simp]
theorem AuxNs4161.aux_eq_lem_11983 (s : AuxNs4161 p I 1 E)
    (hmax : sheafDef_4 s) :
    (s.auxDef_2183 hmax).sheafDef_6 = s.sheafDef_6 := rfl

end h_step_51457

end AuxNs6572
