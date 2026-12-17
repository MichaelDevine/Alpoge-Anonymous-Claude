import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafList6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

noncomputable section

namespace AuxNs6572

section Splitting

variable {X : Scheme.{u}}

def auxDef_11014 (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    X.IdealSheafData × X.IdealSheafData :=
  if h : ∃ q : X.IdealSheafData × X.IdealSheafData, AuxNs6137 E I q.1 q.2 then
    h.choose
  else (⊤, I)

def sheafListDef_10 (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (auxDef_11014 E I).1

def sheafListDef_9 (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (auxDef_11014 E I).2

theorem of_sheaf_list_lem_14 (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (h : ∃ q : X.IdealSheafData × X.IdealSheafData, AuxNs6137 E I q.1 q.2) :
    AuxNs6137 E I (sheafListDef_10 E I) (sheafListDef_9 E I) := by
  unfold sheafListDef_10 sheafListDef_9 auxDef_11014
  rw [dif_pos h]
  exact h.choose_spec

end Splitting

section h_step_45772

variable {X : Scheme.{u}}

def sheafDef_11 (N : X.IdealSheafData) : ℕ :=
  sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ aux_sym_9990 N x}

def sheafDef_16 (N : X.IdealSheafData) (S : Set ↥X) : ℕ :=
  sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N x}

end h_step_45772

section h_step_30721

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def sheafOptionDef (s : AuxNs3839 p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : AuxNs4161 (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    Option (AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : (AuxStruct155.auxDef_8343 t.toAuxStruct71).AuxNs5738 (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length) then
    some ((AuxStruct155.auxDef_8343 t.toAuxStruct71).schemeSheafListDef_44 (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def sheafDef_5 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : AuxNs4161 (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    AuxNs3839 p I m E :=
  match sheafOptionDef s J μ t with
  | some d => s.auxDef_279 d hinv
  | none => s

end h_step_30721

section h_step_2786

def sheafDef_13 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) : AuxNs6492.{u} where
  base := T.base
  instField := T.instField
  scheme := s.obj s.length
  aux_sym_535 := s.proj s.length ≫ T.aux_sym_535
  ideal := J
  mult := μ
  boundary := s.boundary s.length

def sheafDef_19 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → S.AuxNs274)
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary :=
  if h : (sheafDef_13 T s J μ).dim ≤ T.dim then
    sheafDef_5 hinv s J μ (rc (sheafDef_13 T s J μ) h)
  else s

def auxDef_11941 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → S.AuxNs274) :
    ℕ → AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary
  | 0 => schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary
  | n + 1 =>
    if T.mult ≤
          sheafDef_11 (sheafListDef_9 ((auxDef_11941 hinv T rc n).boundary
            (auxDef_11941 hinv T rc n).length)
            ((auxDef_11941 hinv T rc n).ideal (auxDef_11941 hinv T rc n).length)) ∧
        (aux_sym_2398
            (sheafListDef_9 ((auxDef_11941 hinv T rc n).boundary
              (auxDef_11941 hinv T rc n).length)
              ((auxDef_11941 hinv T rc n).ideal (auxDef_11941 hinv T rc n).length))
            (sheafDef_11 (sheafListDef_9 ((auxDef_11941 hinv T rc n).boundary
              (auxDef_11941 hinv T rc n).length)
              ((auxDef_11941 hinv T rc n).ideal
                (auxDef_11941 hinv T rc n).length)))).Nonempty then
      sheafDef_19 hinv T rc (auxDef_11941 hinv T rc n)
        (sheafListDef_9 ((auxDef_11941 hinv T rc n).boundary
          (auxDef_11941 hinv T rc n).length)
          ((auxDef_11941 hinv T rc n).ideal (auxDef_11941 hinv T rc n).length))
        (sheafDef_11 (sheafListDef_9 ((auxDef_11941 hinv T rc n).boundary
          (auxDef_11941 hinv T rc n).length)
          ((auxDef_11941 hinv T rc n).ideal (auxDef_11941 hinv T rc n).length)))
    else auxDef_11941 hinv T rc n

def aux_sym_3614 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → S.AuxNs274) :
    AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary :=
  auxDef_11941 hinv T rc (sheafDef_11 (sheafListDef_9 T.boundary T.ideal) + 1)

def auxDef_14133 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → S.AuxNs274)
    (s₀ : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    ℕ → AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary
  | 0 => s₀
  | n + 1 =>
    if 1 ≤
        sheafDef_16
          (sheafListDef_9 ((auxDef_14133 hinv T rc s₀ n).boundary
            (auxDef_14133 hinv T rc s₀ n).length)
            ((auxDef_14133 hinv T rc s₀ n).ideal (auxDef_14133 hinv T rc s₀ n).length))
          (aux_sym_2398 ((auxDef_14133 hinv T rc s₀ n).ideal
            (auxDef_14133 hinv T rc s₀ n).length) T.mult) then
      sheafDef_19 hinv T rc (auxDef_14133 hinv T rc s₀ n)
        (sheafListDef_9 ((auxDef_14133 hinv T rc s₀ n).boundary
            (auxDef_14133 hinv T rc s₀ n).length)
            ((auxDef_14133 hinv T rc s₀ n).ideal (auxDef_14133 hinv T rc s₀ n).length) ^ T.mult ⊔
          (auxDef_14133 hinv T rc s₀ n).ideal (auxDef_14133 hinv T rc s₀ n).length ^
            sheafDef_16
              (sheafListDef_9 ((auxDef_14133 hinv T rc s₀ n).boundary
                (auxDef_14133 hinv T rc s₀ n).length)
                ((auxDef_14133 hinv T rc s₀ n).ideal (auxDef_14133 hinv T rc s₀ n).length))
              (aux_sym_2398 ((auxDef_14133 hinv T rc s₀ n).ideal
                (auxDef_14133 hinv T rc s₀ n).length) T.mult))
        (T.mult *
          sheafDef_16
            (sheafListDef_9 ((auxDef_14133 hinv T rc s₀ n).boundary
              (auxDef_14133 hinv T rc s₀ n).length)
              ((auxDef_14133 hinv T rc s₀ n).ideal (auxDef_14133 hinv T rc s₀ n).length))
            (aux_sym_2398 ((auxDef_14133 hinv T rc s₀ n).ideal
              (auxDef_14133 hinv T rc s₀ n).length) T.mult))
    else auxDef_14133 hinv T rc s₀ n

def auxDef_11198 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → S.AuxNs274) :
    AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary :=
  auxDef_14133 hinv T rc (aux_sym_3614 hinv T rc)
    (sheafDef_16
      (sheafListDef_9 ((aux_sym_3614 hinv T rc).boundary (aux_sym_3614 hinv T rc).length)
        ((aux_sym_3614 hinv T rc).ideal (aux_sym_3614 hinv T rc).length))
      (aux_sym_2398 ((aux_sym_3614 hinv T rc).ideal (aux_sym_3614 hinv T rc).length) T.mult) + 1)

def auxDef_6762 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → S.AuxNs274) :
    AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary :=
  (auxDef_11198 hinv T rc).auxDef_279
    (AuxNs3839.aux_decl_829
      (auxDef_8669 hinv
        (sheafDef_13 T (auxDef_11198 hinv T rc)
          ((auxDef_11198 hinv T rc).ideal (auxDef_11198 hinv T rc).length) T.mult)))
    hinv

def auxDef_7918 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → S.AuxNs274) : T.AuxNs274 :=
  if aux_sym_2398 T.ideal T.mult = ∅ then
    schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary
  else
    (auxDef_6762 hinv T rc).auxDef_2183

end h_step_2786

end AuxNs6572

end
