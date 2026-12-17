import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

section Combinatorics

variable {Y : Scheme.{u}}

def sheafFinsetListDef (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Y.IdealSheafData :=
  ⨆ j ∈ J, L.get j

@[simp]
theorem i_sup_eq_of_sheaf_finset_lem (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) :
    sheafFinsetListDef L J = ⨆ j ∈ J, L.get j := rfl

def aux_decl_433 (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Set (Set ↥Y) :=
  {C | IsIrreducible C ∧ C ⊆ ((sheafFinsetListDef L J).support : Set ↥Y) ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ ((sheafFinsetListDef L J).support : Set ↥Y) → C' = C}

open Classical in
def sheafDef_15 (I : Y.IdealSheafData) (C : Set ↥Y) : ℕ∞ :=
  if h : IsIrreducible C then aux_sym_9990 I h.genericPoint else 0

def sheafFinsetCardDef_4 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ)
    (J : Finset (Fin L.length)) (C : Set ↥Y) : Prop :=
  J.card = r ∧ C ∈ aux_decl_433 L J ∧ (m : ℕ∞) ≤ sheafDef_15 I C

def sheafFinsetListDef_4 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), sheafFinsetCardDef_4 I m L r J C}

def auxDef_4097 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ∞ :=
  ⨆ (J : Finset (Fin L.length)) (C : Set ↥Y)
    (_ : sheafFinsetCardDef_4 I m L (sheafFinsetListDef_4 I m L) J C), sheafDef_15 I C

def auxDef_13083 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) : Prop :=
  ∃ C : Set ↥Y, sheafFinsetCardDef_4 I m L (sheafFinsetListDef_4 I m L) J C ∧ sheafDef_15 I C = auxDef_4097 I m L

def finsetSumDef_132 {n : ℕ} (J : Finset (Fin n)) : ℕ :=
  ∑ j ∈ J, 2 ^ (n - 1 - (j : ℕ))

def sheafFinsetListDef_3 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sSup {c : ℕ | ∃ J : Finset (Fin L.length), auxDef_13083 I m L J ∧ finsetSumDef_132 J = c}

open Classical in
def sheafFinsetListDef_2 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    Finset (Fin L.length) :=
  if h : ∃ J : Finset (Fin L.length), auxDef_13083 I m L J ∧ finsetSumDef_132 J = sheafFinsetListDef_3 I m L then
    h.choose
  else ∅

def sheafListIUnionDef (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Set ↥Y :=
  ⋃₀ {C : Set ↥Y |
    sheafFinsetCardDef_4 I m L (sheafFinsetListDef_4 I m L) (sheafFinsetListDef_2 I m L) C ∧ sheafDef_15 I C = auxDef_4097 I m L}

def schemeSheafDef_63 {V : Scheme.{u}} (ι : V ⟶ Y) (S : Set ↥V) (hS : IsOpen S) : Y.IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (AlgebraicGeometry.Scheme.Opens.ι (X := V) ⟨S, hS⟩ ≫ ι)

open Classical in
def sheafListDef_13 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Y.IdealSheafData :=
  if h : sheafFinsetListDef_4 I m L ≠ 0 ∧
      IsOpen (⇑(sheafFinsetListDef L (sheafFinsetListDef_2 I m L)).subschemeι.base ⁻¹' sheafListIUnionDef I m L) then
    schemeSheafDef_63 (sheafFinsetListDef L (sheafFinsetListDef_2 I m L)).subschemeι
      (⇑(sheafFinsetListDef L (sheafFinsetListDef_2 I m L)).subschemeι.base ⁻¹' sheafListIUnionDef I m L) h.2
  else ⊤

end Combinatorics

namespace AuxNs3839

section h_step_2786

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def sheafDef_28 (d : AuxNs3839 p I m E) : (d.obj d.length).IdealSheafData :=
  sheafListDef_13 (d.ideal d.length) m (d.boundary d.length)

def sheafComapDef_14 (d : AuxNs3839 p I m E) : Prop :=
  sheafDef_28 d ≠ ⊤ ∧
  AlgebraicGeometry.Smooth ((sheafDef_28 d).subschemeι ≫ d.proj d.length ≫ p) ∧
  AuxNs3933 (d.proj d.length ≫ p) (sheafDef_28 d) (d.boundary d.length) ∧
  (((sheafDef_28 d).support : Set ↥(d.obj d.length)) ⊆ aux_sym_2398 (d.ideal d.length) m) ∧
  (∃ B : (AuxNs4921 (sheafDef_28 d)).IdealSheafData,
    ((sheafDef_28 d).comap (AuxNs4921.proj (sheafDef_28 d))) ^ m * B =
      (d.ideal d.length).comap (AuxNs4921.proj (sheafDef_28 d)))

open Classical in
def auxDef_3552 (hinv : SchemeSheafListStruct6.{u}) (d : AuxNs3839 p I m E) :
    AuxNs3839 p I m E :=
  if h : sheafComapDef_14 d then
    d.auxDef_279
      (schemeSheafListDef_10 (d.proj d.length ≫ p) (d.ideal d.length) m (d.boundary d.length)
        (sheafDef_28 d) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) hinv
  else d

def auxDef_9577 (hinv : SchemeSheafListStruct6.{u}) (d : AuxNs3839 p I m E) :
    ℕ → AuxNs3839 p I m E
  | 0 => d
  | (n + 1) => auxDef_3552 hinv (auxDef_9577 hinv d n)

theorem aux_eq_lem_11915 (hinv : SchemeSheafListStruct6.{u}) (d : AuxNs3839 p I m E) :
    auxDef_9577 hinv d 0 = d := rfl

theorem aux_eq_lem_14858 (hinv : SchemeSheafListStruct6.{u}) (d : AuxNs3839 p I m E) (n : ℕ) :
    auxDef_9577 hinv d (n + 1) = auxDef_3552 hinv (auxDef_9577 hinv d n) := rfl

def auxDef_8144 (hinv : SchemeSheafListStruct6.{u}) (d : AuxNs3839 p I m E) (n : ℕ) : Prop :=
  (auxDef_9577 hinv d (n + 1)).length = (auxDef_9577 hinv d n).length

end h_step_2786

end AuxNs3839

section Seq

variable {k : Type u} [Field k] {X : Scheme.{u}}

def schemeSheafListDef_29 (hinv : SchemeSheafListStruct6.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : AuxNs3839 p I m E :=
  AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E)
    (sInf {n : ℕ | AuxNs3839.auxDef_8144 hinv (schemeSheafListDef_45 p I m E) n})

end Seq

def auxDef_8669 (hinv : SchemeSheafListStruct6.{u}) : AuxNs588.{u} :=
  fun T => (schemeSheafListDef_29 hinv T.aux_sym_535 T.ideal T.mult T.boundary).auxDef_2183

theorem aux_lem_6215 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u}) :
    auxDef_8669 hinv T =
      (schemeSheafListDef_29 hinv T.aux_sym_535 T.ideal T.mult T.boundary).auxDef_2183 := rfl

end AuxNs6572

end
