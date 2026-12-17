import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafSubmodule5
import Reductions.Scheme.SchemeSheafComap5
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

structure AuxNs3524 {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : AuxStruct71 X') (s : AuxStruct71 X) where
  comp : ∀ i : ℕ, i ≤ t.length → (t.auxDef_136 i ⟶ s.auxDef_136 i)
  comp_zero : comp 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g
  pullback : ∀ i : ℕ, ∀ hi : i < t.length,
    IsPullback (comp (i + 1) hi) (t.aux_sym_1013 i) (s.aux_sym_1013 i) (comp i hi.le)
  length_eq : t.length = s.length
  center_eq : ∀ i : ℕ, ∀ hi : i < t.length,
    t.center i = (s.center i).comap (comp i hi.le)

namespace AuxNs3524

variable {X' X : Scheme.{u}} {g : X' ⟶ X} {t : AuxStruct71 X'} {s : AuxStruct71 X}

theorem aux_sym_4903 (D : AuxNs3524 g t s) : AuxNs1146 g t s :=
  ⟨D.length_eq, D.comp, D.comp_zero, D.pullback, D.center_eq⟩

theorem aux_eq_lem_6253 (D : AuxNs3524 g t s) :
    D.comp 0 (Nat.zero_le _) = t.isoZero.hom ≫ g ≫ s.isoZero.inv := by
  rw [← Category.assoc, ← D.comp_zero, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem of_scheme_lem_158 {W₁ W₂ W₃ h_step_51886 : Scheme.{u}}
    {fst : W₁ ⟶ W₂} {snd : W₁ ⟶ W₃} {f : W₂ ⟶ h_step_51886} {gg : W₃ ⟶ h_step_51886}
    (sq : IsPullback fst snd f gg) (hf : AlgebraicGeometry.Flat f) :
    AlgebraicGeometry.Flat snd :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq hf

theorem aux_lem_5390 [AlgebraicGeometry.Flat g] (D : AuxNs3524 g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have sq : IsPullback t.isoZero.hom (D.comp 0 hi) g s.isoZero.hom :=
        IsPullback.of_horiz_isIso ⟨D.comp_zero.symm⟩
      exact of_scheme_lem_158 sq inferInstance
  | succ j ih =>
      intro hi
      have hjl : j < t.length := hi
      exact of_scheme_lem_158 (D.pullback j hjl).flip (ih hjl.le)

theorem aux_surjective_lem [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    (D : AuxNs3524 g t s) (i : ℕ) (hi : i ≤ t.length) :
    AlgebraicGeometry.Surjective (D.comp i hi) :=
  (aux_le_lem_10024 g t s t.length D.comp D.comp_zero D.pullback i hi).2

end AuxNs3524

noncomputable def AuxNs1146.schemeDef_24 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : AuxStruct71 X'} {s : AuxStruct71 X} (h : AuxNs1146 g t s) :
    AuxNs3524 g t s where
  comp := h.2.choose
  comp_zero := h.2.choose_spec.1
  pullback := h.2.choose_spec.2.1
  length_eq := h.eq_of_scheme_lem_4
  center_eq := h.2.choose_spec.2.2

theorem AuxNs3839.le_of_scheme_sheaf_lem_31 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : AuxNs3839 p I m E) {i : ℕ} (hi : i ≤ t.length) :
    i ≤ t.auxDef_2183.toAuxStruct71.length := by
  rw [AuxNs3839.aux_eq_lem_1731, AuxStruct155.aux_eq_lem_6695]
  exact hi

theorem AuxNs3839.lt_of_scheme_sheaf_lem_10 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : AuxNs3839 p I m E) {i : ℕ} (hi : i < t.length) :
    i < t.auxDef_2183.toAuxStruct71.length := by
  rw [AuxNs3839.aux_eq_lem_1731, AuxStruct155.aux_eq_lem_6695]
  exact hi

section Data

variable {k : Type u} [Field k] {X' X : Scheme.{u}} {q : X' ⟶ Spec (CommRingCat.of k)}
  {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : AuxStruct155 X}

def AuxNs3839.comapDef_16
    (t : AuxNs3839 q (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ d.obj i :=
  D.comp i (t.le_of_scheme_sheaf_lem_31 hi)

theorem AuxNs3839.eq_of_comap_lem_3
    (t : AuxNs3839 q (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (i : ℕ) (hi : i ≤ t.length) :
    t.comapDef_16 D i hi = D.comp i (t.le_of_scheme_sheaf_lem_31 hi) := rfl

theorem AuxNs3839.eq_of_comap_lem_4
    (t : AuxNs3839 q (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203) :
    t.comapDef_16 D 0 (Nat.zero_le _) ≫ d.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

theorem AuxNs3839.of_comap_lem_10 [AlgebraicGeometry.Flat g]
    (t : AuxNs3839 q (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (t.comapDef_16 D i hi) := by
  rw [AuxNs3839.eq_of_comap_lem_3]
  exact D.aux_lem_5390 i (t.le_of_scheme_sheaf_lem_31 hi)

theorem AuxNs3839.surjective_of_comap_lem [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (t : AuxNs3839 q (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Surjective (t.comapDef_16 D i hi) := by
  rw [AuxNs3839.eq_of_comap_lem_3]
  exact D.aux_surjective_lem i (t.le_of_scheme_sheaf_lem_31 hi)

theorem AuxNs3839.eq_of_comap_lem_6
    (t : AuxNs3839 q (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203) :
    t.length = d.length := by
  have h := D.length_eq
  rw [AuxNs3839.aux_eq_lem_1731] at h
  simpa only [AuxStruct155.aux_eq_lem_6695] using h

theorem AuxNs3839.le_of_comap_lem_2
    (t : AuxNs3839 q (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (i : ℕ) (hi : i < t.length) :
    IsPullback (t.comapDef_16 D (i + 1) (show i + 1 ≤ t.length from hi)) (t.map i) (d.map i)
      (t.comapDef_16 D i hi.le) := by
  have h := D.pullback i (t.lt_of_scheme_sheaf_lem_10 hi)
  rw [AuxNs3839.aux_eq_lem_12104, AuxStruct155.aux_eq_lem_15066] at h
  exact h

theorem AuxNs3839.le_of_comap_lem_4
    (t : AuxNs3839 q (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (i : ℕ) (hi : i < t.length) :
    t.comapDef_16 D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.comapDef_16 D i hi.le :=
  (t.le_of_comap_lem_2 D i hi).w

theorem AuxNs3839.comap_eq_lem_13
    (t : AuxNs3839 q (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (i : ℕ) (hi : i < t.length) :
    t.center i = (d.center i).comap (t.comapDef_16 D i hi.le) :=
  D.center_eq i (t.lt_of_scheme_sheaf_lem_10 hi)

theorem AuxNs3839.comap_le_lem_6
    (t : AuxNs3839 q (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (i : ℕ) (hi : i < t.length) :
    schemeSheafComapDef_21 (t.map i) (t.center i) =
      (schemeSheafComapDef_21 (d.map i) (d.center i)).comap
        (t.comapDef_16 D (i + 1) (show i + 1 ≤ t.length from hi)) := by
  have hc : t.center i = (d.center i).comap (t.comapDef_16 D i hi.le) := t.comap_eq_lem_13 D i hi
  have hsq : t.comapDef_16 D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.comapDef_16 D i hi.le := t.le_of_comap_lem_4 D i hi
  rw [comap_eq_of_scheme_sheaf_lem_77, comap_eq_of_scheme_sheaf_lem_77, hc, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem AuxNs3839.comap_eq_of_sheaf_lem_8
    (t : AuxNs3839 q (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (aux_sym_2075 : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 (d.map i) (d.center i) ^ m * B =
        (d.schemeSheafComapDef_4 I m i).comap (d.map i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i = (d.schemeSheafComapDef_4 I m i).comap (t.comapDef_16 D i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.comapDef_16 D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.eq_of_comap_lem_4 D
      rw [t.aux_sym_3230, d.comap_eq_of_scheme_sheaf_lem_220 I m, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, h0]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h_step_4516 : j < d.length := by
        have hlen := t.eq_of_comap_lem_6 D
        omega
      have hct : schemeSheafComapDef_21 (d.map j) (d.center j) ^ m * d.schemeSheafComapDef_4 I m (j + 1) =
          (d.schemeSheafComapDef_4 I m j).comap (d.map j) :=
        d.comap_of_scheme_sheaf_lem_29 I m j (aux_sym_2075 j h_step_4516)
      have h_step_36500 : schemeSheafComapDef_21 (t.map j) (t.center j) =
          (schemeSheafComapDef_21 (d.map j) (d.center j)).comap (t.comapDef_16 D (j + 1) hi) :=
        t.comap_le_lem_6 D j hj
      have hcomp : t.comapDef_16 D (j + 1) hi ≫ d.map j = t.map j ≫ t.comapDef_16 D j hj.le :=
        t.le_of_comap_lem_4 D j hj
      have h_step_38333 : t.ideal j = (d.schemeSheafComapDef_4 I m j).comap (t.comapDef_16 D j hj.le) := ih hj.le
      have hsucc : schemeSheafComapDef_21 (t.map j) (t.center j) ^ m * t.ideal (j + 1) =
          (t.ideal j).comap (t.map j) := t.fld_2193 j hj
      have main : schemeSheafComapDef_21 (t.map j) (t.center j) ^ m *
          (d.schemeSheafComapDef_4 I m (j + 1)).comap (t.comapDef_16 D (j + 1) hi) =
          schemeSheafComapDef_21 (t.map j) (t.center j) ^ m * t.ideal (j + 1) := by
        rw [hsucc, h_step_38333, h_step_36500, ← Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2,
          ← Scheme.IdealSheafData.aux_sym_10190, hct, ← Scheme.IdealSheafData.comap_comp,
          ← Scheme.IdealSheafData.comap_comp, hcomp]
      exact (((of_scheme_sheaf_lem_269
        (t.fld_1324 j hj)).pow m).aux_eq_lem_5972 main).symm

theorem AuxNs3839.comap_eq_lem_18 [AlgebraicGeometry.Flat g]
    (t : AuxNs3839 q (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (h_step_3918 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (h_step_41961 : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.boundary i = (d.aux_sym_5934 E i).map (fun A => A.comap (t.comapDef_16 D i hi)) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.comapDef_16 D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.eq_of_comap_lem_4 D
      have key : ∀ A : X.IdealSheafData,
          (A.comap g).comap t.isoZero.hom =
            (A.comap d.isoZero.hom).comap (t.comapDef_16 D 0 hi) := by
        intro A
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h0]
      rw [AuxNs3839.boundary_zero, AuxStruct155.comap_eq_of_scheme_sheaf_lem_88]
      simp only [List.map_map, Function.comp_def, key]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have hlen : t.length = d.length := t.eq_of_comap_lem_6 D
      have h_step_4516 : j < d.length := by omega
      have : IsLocallyNoetherian (d.obj (j + 1)) := h_step_3918 (j + 1) h_step_4516
      have : IsLocallyNoetherian (t.obj (j + 1)) := h_step_41961 (j + 1) hi
      have : AlgebraicGeometry.Flat (t.comapDef_16 D j hj.le) := t.of_comap_lem_10 D j hj.le
      have hst : ∀ A : (d.obj j).IdealSheafData,
          schemeSheafDef_9 (t.map j) (t.center j) (A.comap (t.comapDef_16 D j hj.le)) =
            (schemeSheafDef_9 (d.map j) (d.center j) A).comap (t.comapDef_16 D (j + 1) hi) := by
        intro A
        have h := comap_eq_of_scheme_sheaf_lem_159 (d.map j)
          (t.comapDef_16 D j hj.le) (t.map j) (t.comapDef_16 D (j + 1) hi)
          (t.le_of_comap_lem_2 D j hj) (d.center j) A (d.fld_1324 j h_step_4516)
        rw [h, t.comap_eq_lem_13 D j hj]
      have h_step_36500 : schemeSheafComapDef_21 (t.map j) (t.center j) =
          (schemeSheafComapDef_21 (d.map j) (d.center j)).comap (t.comapDef_16 D (j + 1) hi) :=
        t.comap_le_lem_6 D j hj
      rw [t.fld_44 j hj, ih hj.le, d.of_scheme_sheaf_lem_39 E j]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
        Function.comp_def, hst, h_step_36500]

end Data

end AuxNs6572

end
