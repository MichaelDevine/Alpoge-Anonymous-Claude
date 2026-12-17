import Mathlib
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeSheafDef_75 {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) : X.IdealSheafData :=
  (I.subschemeι ≫ σ).ker

theorem eq_of_scheme_sheaf_lem_104 {S X : Scheme.{u}} (f : S ⟶ X) (I : S.IdealSheafData) :
    I.map f = schemeSheafDef_75 f I := rfl

theorem eq_of_scheme_sheaf_lem_282 {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) (I : W.IdealSheafData) :
    schemeSheafDef_75 (g ≫ w) I = schemeSheafDef_75 w (schemeSheafDef_75 g I) := by
  simp only [← eq_of_scheme_sheaf_lem_104, Scheme.IdealSheafData.map_comp]

theorem eq_of_scheme_sheaf_lem_244 {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) :
    schemeSheafDef_75 σ I = (I.subschemeι ≫ σ).ker := rfl

def AuxStruct71.AuxNs202 {X : Scheme.{u}} (B B' : AuxStruct71 X) : Prop :=
  B.length = B'.length ∧
    ∃ e : ∀ i : ℕ, i ≤ B.length → (B.auxDef_136 i ≅ B'.auxDef_136 i),
      ((e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.aux_sym_1013 i = B.aux_sym_1013 i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (B'.center i).comap (e i hi.le).hom = B.center i)

theorem AuxStruct71.of_scheme_lem_83 {X : Scheme.{u}} (B : AuxStruct71 X) : B.AuxNs202 B := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩ <;> simp

def schemeComapDef_11 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : AuxStruct71 X) (aux_sym_2288 : AuxStruct71 S) : Prop :=
  aux_sym_2288.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ aux_sym_2288.length → (aux_sym_2288.auxDef_136 i ⟶ B.auxDef_136 i),
      (∀ i : ℕ, ∀ hi : i ≤ aux_sym_2288.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = aux_sym_2288.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < aux_sym_2288.length,
        σ (i + 1) hi ≫ B.aux_sym_1013 i = aux_sym_2288.aux_sym_1013 i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < aux_sym_2288.length,
        aux_sym_2288.center i = (B.center i).comap (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < aux_sym_2288.length,
        (σ (i + 1) hi).ker =
          schemeSheafDef_9 (B.aux_sym_1013 i) (B.center i) (σ i hi.le).ker)

def AuxNs6746 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (aux_sym_2288 : AuxStruct71 S) (B : AuxStruct71 X) : Prop :=
  aux_sym_2288.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ aux_sym_2288.length → (aux_sym_2288.auxDef_136 i ⟶ B.auxDef_136 i),
      (∀ i : ℕ, ∀ hi : i ≤ aux_sym_2288.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = aux_sym_2288.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < aux_sym_2288.length,
        σ (i + 1) hi ≫ B.aux_sym_1013 i = aux_sym_2288.aux_sym_1013 i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < aux_sym_2288.length,
        B.center i = schemeSheafDef_75 (σ i hi.le) (aux_sym_2288.center i)) ∧
      (∀ i : ℕ, ∀ hi : i < aux_sym_2288.length,
        (σ (i + 1) hi).ker =
          schemeSheafDef_9 (B.aux_sym_1013 i) (B.center i) (σ i hi.le).ker)

theorem AuxNs6746.eq_of_scheme_lem_4 {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {aux_sym_2288 : AuxStruct71 S} {B : AuxStruct71 X} (h : AuxNs6746 j aux_sym_2288 B) :
    aux_sym_2288.length = B.length := h.1

def AuxNs1146 {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (B' : AuxStruct71 X') (B : AuxStruct71 X) : Prop :=
  B'.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ B'.length → (B'.auxDef_136 i ⟶ B.auxDef_136 i),
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = B'.isoZero.hom ≫ φ) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        IsPullback (σ (i + 1) hi) (B'.aux_sym_1013 i) (B.aux_sym_1013 i) (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        B'.center i = (B.center i).comap (σ i hi.le))

private def schemeDef_176 {X' X : Scheme.{u}} (g : X' ⟶ X) (t : AuxStruct71 X') (s : AuxStruct71 X)
    (i : ℕ) (aux_sym_8999 : i = 0) : t.auxDef_136 i ⟶ s.auxDef_136 i :=
  eqToHom (congrArg t.auxDef_136 aux_sym_8999) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
    eqToHom (congrArg s.auxDef_136 aux_sym_8999).symm

theorem AuxNs1146.of_scheme_lem_524 {X' X : Scheme.{u}} (g : X' ⟶ X) (t : AuxStruct71 X')
    (s : AuxStruct71 X) (ht : t.length = 0) (hs : s.length = 0) :
    AuxNs1146 g t s := by
  refine ⟨ht.trans hs.symm,
    fun i hi => schemeDef_176 g t s i (Nat.eq_zero_of_le_zero (le_of_le_of_eq hi ht)),
    ?_, ?_, ?_⟩
  · simp [schemeDef_176]
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)

theorem AuxNs1146.eq_of_scheme_lem_4 {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {B' : AuxStruct71 X'} {B : AuxStruct71 X} (h : AuxNs1146 φ B' B) :
    B'.length = B.length := h.1

end AuxNs6572
