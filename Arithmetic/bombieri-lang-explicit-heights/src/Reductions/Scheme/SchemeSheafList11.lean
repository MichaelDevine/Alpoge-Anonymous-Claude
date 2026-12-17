import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeRingHomCompact2
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped Classical

noncomputable section

namespace AuxNs6572

namespace AuxNs2495

def auxDef_8326 (T : AuxNs6492.{u}) : T.AuxNs274 :=
  (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary).auxDef_2183

def sheafDef_23 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : AuxNs4495 p U n) (j : Fin n) : Prop :=
  c.finsetDef_119 {j} ≤ schemeSheafComapDef_13 (sheafDef_2 k p I m) U

structure AuxNs2538 (T : AuxNs6492.{u}) : Type (u + 1) where
  idx : Type u
  fld_2376 : Finite idx
  fld_601 : idx → T.scheme.Opens
  aux_sym_1279 : (i : idx) → (fld_601 i).toScheme.IdealSheafData

instance h_step_40557 {T : AuxNs6492.{u}} (D : AuxNs2538 T) : Finite D.idx :=
  D.fld_2376

structure SheafISupStruct (T : AuxNs6492.{u}) (D : AuxNs2538 T)
    (hft : LocallyOfFiniteType T.aux_sym_535) (W : T.scheme.IdealSheafData) (μ : ℕ) : Prop where
  covers : iSup D.fld_601 = ⊤
  fld_2854 : ∀ i : D.idx, IsAffineOpen (D.fld_601 i)
  dichotomy : ∀ i : D.idx,
    (Disjoint (aux_sym_2398 W μ) ((D.fld_601 i : T.scheme.Opens) : Set ↥T.scheme) ∧
      D.aux_sym_1279 i = ⊤) ∨
    (∃ (n : ℕ) (c : AuxNs4495 T.aux_sym_535 (D.fld_601 i) n) (j : Fin n),
      D.aux_sym_1279 i = c.finsetDef_119 {j} ∧
        @sheafDef_23 T.base _ T.scheme T.aux_sym_535 hft W μ (D.fld_601 i) n c j)

def auxDef_6792 (T : AuxNs6492.{u}) : AuxNs2538 T where
  idx := PUnit.{u + 1}
  fld_2376 := inferInstance
  fld_601 := fun _ => ⊤
  aux_sym_1279 := fun _ => ⊤

def sheafDef_8 (T : AuxNs6492.{u}) (hft : LocallyOfFiniteType T.aux_sym_535)
    (W : T.scheme.IdealSheafData) (μ : ℕ) : AuxNs2538 T :=
  if h : ∃ D : AuxNs2538 T, SheafISupStruct T D hft W μ then h.choose else auxDef_6792 T

def AuxNs2538.aux_sym_134 {T : AuxNs6492.{u}} (D : AuxNs2538 T) : Scheme.{u} :=
  schemeDef_241 T.scheme D.fld_601

def AuxNs2538.auxDef_6827 {T : AuxNs6492.{u}} (D : AuxNs2538 T) : D.aux_sym_134 ⟶ T.scheme :=
  schemeDef_161 T.scheme D.fld_601

def AuxNs2538.ι {T : AuxNs6492.{u}} (D : AuxNs2538 T) (i : D.idx) :
    (D.fld_601 i).toScheme ⟶ D.aux_sym_134 :=
  Sigma.ι (fun i => (D.fld_601 i).toScheme) i

def AuxNs2538.sheafIInfDef {T : AuxNs6492.{u}} (D : AuxNs2538 T) : D.aux_sym_134.IdealSheafData :=
  ⨅ i : D.idx, schemeSheafDef_75 (D.ι i) (D.aux_sym_1279 i)

def AuxNs2538.aux_decl_73 {T : AuxNs6492.{u}} (D : AuxNs2538 T) (W : T.scheme.IdealSheafData)
    (μ : ℕ) : AuxNs6492.{u} where
  base := T.base
  instField := T.instField
  scheme := D.aux_sym_134
  aux_sym_535 := D.auxDef_6827 ≫ T.aux_sym_535
  ideal := W.comap D.auxDef_6827
  mult := μ
  boundary := T.boundary.map (fun aux_sym_4569 => aux_sym_4569.comap D.auxDef_6827)

section zmodPrimeDistDef_6

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def sheafComapDef_15 (s : AuxNs3839 p I m E) (H : X.IdealSheafData) :
    (i : ℕ) → (s.obj i).IdealSheafData
  | 0 => H.comap s.isoZero.hom
  | i + 1 => schemeSheafDef_9 (s.map i) (s.center i) (sheafComapDef_15 s H i)

theorem comap_eq_of_sheaf_lem_21 (s : AuxNs3839 p I m E) (H : X.IdealSheafData) :
    sheafComapDef_15 s H 0 = H.comap s.isoZero.hom := rfl

theorem of_sheaf_lem_24 (s : AuxNs3839 p I m E) (H : X.IdealSheafData) (i : ℕ) :
    sheafComapDef_15 s H (i + 1) =
      schemeSheafDef_9 (s.map i) (s.center i) (sheafComapDef_15 s H i) := rfl

def sheafDef_29 (s : AuxNs3839 p I m E) (H : X.IdealSheafData) :
    (s.obj s.length).IdealSheafData :=
  sheafComapDef_15 s H s.length

theorem eq_of_sheaf_lem_16 (s : AuxNs3839 p I m E) (H : X.IdealSheafData) :
    sheafDef_29 s H = sheafComapDef_15 s H s.length := rfl

def optionDef_121 (s : AuxNs3839 p I m E) (d : AuxStruct155 (s.obj s.length)) :
    Option (AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : d.AuxNs5738 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) then
    some (d.schemeSheafListDef_44 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def auxDef_511 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (d : AuxStruct155 (s.obj s.length)) : AuxNs3839 p I m E :=
  match optionDef_121 s d with
  | some t => s.auxDef_279 t hinv
  | none => s

end zmodPrimeDistDef_6

def sheafDef_20 (S : AuxNs6492.{u}) (hft : LocallyOfFiniteType S.aux_sym_535) :
    S.scheme.IdealSheafData :=
  @schemeSheafDef_39 S.base _ _ S.scheme S.aux_sym_535 hft S.ideal S.mult

def sheafListDef_5 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : AuxNs6492.{u} where
  base := S.base
  instField := S.instField
  scheme := s.obj s.length
  aux_sym_535 := s.proj s.length ≫ S.aux_sym_535
  ideal :=
    @schemeSheafDef_39 S.base _ _ (s.obj s.length) (s.proj s.length ≫ S.aux_sym_535) hft
      (s.ideal s.length) S.mult
  mult := auxDef_11915 S.mult
  boundary := extra ++ (s.boundary s.length).drop keep

def sheafDef_19 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274)
    (S : AuxNs6492.{u}) (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_step_28989 : ℕ) :
    AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary :=
  if hft : LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535) then
    if hdim : (sheafListDef_5 S s hft extra keep).dim ≤ T.dim then
      auxDef_511 hinv s
        (AuxStruct155.auxDef_8343 (rc (sheafListDef_5 S s hft extra keep) hdim h_step_28989).toAuxStruct71)
    else s
  else s

def auxDef_1477 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) (S : AuxNs6492.{u}) :
    ℕ → AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary
  | 0 => schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary
  | j + 1 => sheafDef_19 hinv T rc S (auxDef_1477 hinv T rc S j) [] 0 j

def sheafDef_7 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) (S : AuxNs6492.{u})
    (H : S.scheme.IdealSheafData) : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary :=
  sheafDef_19 hinv T rc S (auxDef_1477 hinv T rc S S.boundary.length)
    [sheafDef_29 (auxDef_1477 hinv T rc S S.boundary.length) H] S.boundary.length 0

def aux_sym_188 (T S : AuxNs6492.{u}) (φ : S.scheme ⟶ T.scheme)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) :
    Option (AuxStruct155 T.scheme) :=
  if h : ∃ d : AuxStruct155 T.scheme,
      AuxNs1146 φ s.toAuxStruct155.auxDef_203 d.auxDef_203 then
    some h.choose
  else
    none

def auxDef_11949 (T : AuxNs6492.{u}) (d : AuxStruct155 T.scheme) : T.AuxNs274 :=
  if h : d.AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary then
    (d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary h).auxDef_2183
  else
    auxDef_8326 T

def aux_decl_30 (T : AuxNs6492.{u}) : AuxNs6492.{u} :=
  T.aux_sym_5079 (T.boundary.filter (fun D => decide (D ≠ ⊤)))

theorem aux_ne_lem_22 (T : AuxNs6492.{u}) :
    aux_decl_30 T = T.aux_sym_5079 (T.boundary.filter (fun D => decide (D ≠ ⊤))) := rfl

@[simp] theorem aux_eq_lem_12165 (T : AuxNs6492.{u}) : (aux_decl_30 T).base = T.base := rfl

@[simp] theorem aux_eq_lem_13869 (T : AuxNs6492.{u}) : (aux_decl_30 T).scheme = T.scheme := rfl

@[simp] theorem aux_eq_lem_4307 (T : AuxNs6492.{u}) : (aux_decl_30 T).aux_sym_535 = T.aux_sym_535 := rfl

@[simp] theorem aux_eq_lem_12143 (T : AuxNs6492.{u}) : (aux_decl_30 T).ideal = T.ideal := rfl

@[simp] theorem aux_eq_lem_3789 (T : AuxNs6492.{u}) : (aux_decl_30 T).mult = T.mult := rfl

@[simp] theorem aux_eq_lem_6408 (T : AuxNs6492.{u}) : (aux_decl_30 T).dim = T.dim := rfl

theorem aux_ne_lem_35 (T : AuxNs6492.{u}) :
    (aux_decl_30 T).boundary = T.boundary.filter (fun D => decide (D ≠ ⊤)) := rfl

def auxDef_11082 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) (aux_sym_6589 : T.AuxNs91) : T.AuxNs274 :=
  have hft : LocallyOfFiniteType (aux_decl_30 T).aux_sym_535 := aux_sym_6589.fld_2769
  let W := sheafDef_20 (aux_decl_30 T) hft
  let μ := auxDef_11915 (aux_decl_30 T).mult
  let D := sheafDef_8 (aux_decl_30 T) hft W μ
  let S := D.aux_decl_73 W μ
  match aux_sym_188 (aux_decl_30 T) S D.auxDef_6827 (sheafDef_7 hinv (aux_decl_30 T) rc S D.sheafIInfDef) with
  | some d => auxDef_11949 T d
  | none => auxDef_8326 T

def aux_sym_278 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) : T.AuxNs274 :=
  if aux_sym_6589 : T.AuxNs91 then
    if aux_sym_2398 T.ideal T.mult = ∅ then auxDef_8326 T else auxDef_11082 hinv T rc aux_sym_6589
  else
    auxDef_8326 T

theorem aux_eq_lem_7615 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) (aux_sym_6589 : T.AuxNs91)
    (h : aux_sym_2398 T.ideal T.mult = ∅) : aux_sym_278 hinv T rc = auxDef_8326 T := by
  unfold aux_sym_278
  rw [dif_pos aux_sym_6589, if_pos h]

def auxDef_10389 (hinv : SchemeSheafListStruct6.{u}) :
    ∀ T : AuxNs6492.{u}, (∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) → T.AuxNs274 :=
  fun T rc => aux_sym_278 hinv T rc

end AuxNs2495

end AuxNs6572

end
