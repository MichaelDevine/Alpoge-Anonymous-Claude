import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeCompactEq
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem of_scheme_lem_296 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (schemeDef_229 p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (schemeAlgHomDef_5 k K))
    (inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p))

theorem of_scheme_lem_413 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (schemeDef_229 p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (schemeAlgHomDef_5 k K))
    (inferInstanceAs (AlgebraicGeometry.QuasiCompact p))

theorem of_scheme_lem_203 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.Smooth (schemeDef_229 p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (schemeAlgHomDef_5 k K))
    (inferInstanceAs (AlgebraicGeometry.Smooth p))

structure AuxNs5119 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) where
  aux_sym_2645 : Scheme.{u}
  aux_sym_4708 : aux_sym_2645 ⟶ Spec (CommRingCat.of k)
  emb : Y ⟶ aux_sym_2645
  fld_1579 : AlgebraicGeometry.IsAffine aux_sym_2645
  fld_1095 : AlgebraicGeometry.Smooth aux_sym_4708
  fld_1483 : AlgebraicGeometry.LocallyOfFiniteType aux_sym_4708
  fld_2624 : AlgebraicGeometry.QuasiCompact aux_sym_4708
  fld_441 : AlgebraicGeometry.IsClosedImmersion emb
  fld_1829 : AuxNs2963 emb.ker
  comp_eq : emb ≫ aux_sym_4708 = p
  sheaf_list_fld : AuxNs918 aux_sym_4708 ([] : List aux_sym_2645.IdealSheafData)

namespace AuxNs5119

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

instance h_step_45484 (D : AuxNs5119 k Y p) :
    AlgebraicGeometry.IsAffine D.aux_sym_2645 := D.fld_1579

instance h_step_17763 (D : AuxNs5119 k Y p) :
    AlgebraicGeometry.Smooth D.aux_sym_4708 := D.fld_1095

instance h_step_50418 (D : AuxNs5119 k Y p) :
    AlgebraicGeometry.LocallyOfFiniteType D.aux_sym_4708 :=
  D.fld_1483

instance h_step_35569 (D : AuxNs5119 k Y p) :
    AlgebraicGeometry.QuasiCompact D.aux_sym_4708 := D.fld_2624

instance h_step_6441 (D : AuxNs5119 k Y p) :
    AlgebraicGeometry.IsClosedImmersion D.emb := D.fld_441

end AuxNs5119

def schemeSheafListDef_25 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
    (q : A ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (e : Y ⟶ A) [AlgebraicGeometry.IsClosedImmersion e]
    (aux_sym_5181 : AuxNs2963 e.ker) (hcomp : e ≫ q = p)
    (h_step_52795 : AuxNs918 q ([] : List A.IdealSheafData)) :
    AuxNs5119 k Y p where
  aux_sym_2645 := A
  aux_sym_4708 := q
  emb := e
  fld_1579 := inferInstance
  fld_1095 := inferInstance
  fld_1483 := inferInstance
  fld_2624 := inferInstance
  fld_441 := inferInstance
  fld_1829 := aux_sym_5181
  comp_eq := hcomp
  sheaf_list_fld := h_step_52795

namespace AuxNs5119

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem aux_lem_23760 (D : AuxNs5119 k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    (schemeDef_148 p K ≫ D.emb) ≫ D.aux_sym_4708 =
      schemeDef_229 p K ≫ schemeAlgHomDef_5 k K := by
  rw [Category.assoc, D.comp_eq]
  exact pullback.condition

def auxDef_6768 (D : AuxNs5119 k Y p) (K : Type u) [Field K] [Algebra k K] :
    aux_sym_125 p K ⟶ aux_sym_125 D.aux_sym_4708 K :=
  pullback.lift (schemeDef_148 p K ≫ D.emb) (schemeDef_229 p K)
    (aux_lem_23760 D K)

@[simp]
theorem aux_eq_lem_12908 (D : AuxNs5119 k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    D.auxDef_6768 K ≫ schemeDef_148 D.aux_sym_4708 K = schemeDef_148 p K ≫ D.emb :=
  pullback.lift_fst _ _ _

@[simp]
theorem aux_eq_lem_7748 (D : AuxNs5119 k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    D.auxDef_6768 K ≫ schemeDef_229 D.aux_sym_4708 K = schemeDef_229 p K :=
  pullback.lift_snd _ _ _

theorem aux_lem_17690 (D : AuxNs5119 k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    IsPullback (D.auxDef_6768 K) (schemeDef_148 p K) (schemeDef_148 D.aux_sym_4708 K)
      D.emb := by
  have h_step_34892 : IsPullback (D.auxDef_6768 K ≫ schemeDef_229 D.aux_sym_4708 K)
      (schemeDef_148 p K) (schemeAlgHomDef_5 k K) (D.emb ≫ D.aux_sym_4708) := by
    rw [aux_eq_lem_7748 D K, D.comp_eq]
    exact (IsPullback.of_hasPullback p (schemeAlgHomDef_5 k K)).flip
  exact IsPullback.of_right h_step_34892 (aux_eq_lem_12908 D K)
    (IsPullback.of_hasPullback D.aux_sym_4708 (schemeAlgHomDef_5 k K)).flip

theorem aux_lem_31470 (D : AuxNs5119 k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.auxDef_6768 K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (aux_lem_17690 D K).flip D.fld_441

instance h_step_26504 (D : AuxNs5119 k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.auxDef_6768 K) :=
  aux_lem_31470 D K

theorem aux_lem_15278 (D : AuxNs5119 k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsAffine (aux_sym_125 D.aux_sym_4708 K) :=
  of_scheme_lem_26 D.aux_sym_4708 K

theorem aux_lem_16871 (D : AuxNs5119 k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    AlgebraicGeometry.Smooth (schemeDef_229 D.aux_sym_4708 K) :=
  of_scheme_lem_203 D.aux_sym_4708 K

theorem aux_lem_16355 (D : AuxNs5119 k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (schemeDef_229 D.aux_sym_4708 K) :=
  of_scheme_lem_296 D.aux_sym_4708 K

theorem aux_lem_1138 (D : AuxNs5119 k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (schemeDef_229 D.aux_sym_4708 K) :=
  of_scheme_lem_413 D.aux_sym_4708 K

def sheafListDef_12 (D : AuxNs5119 k Y p) (K : Type u) [Field K] [CharZero K]
    [Algebra k K]
    (aux_sym_5181 : AuxNs2963 (D.auxDef_6768 K).ker)
    (h_step_52795 : AuxNs918 (schemeDef_229 D.aux_sym_4708 K)
      ([] : List (aux_sym_125 D.aux_sym_4708 K).IdealSheafData)) :
    AuxNs5119 K (aux_sym_125 p K) (schemeDef_229 p K) where
  aux_sym_2645 := aux_sym_125 D.aux_sym_4708 K
  aux_sym_4708 := schemeDef_229 D.aux_sym_4708 K
  emb := D.auxDef_6768 K
  fld_1579 := aux_lem_15278 D K
  fld_1095 := aux_lem_16871 D K
  fld_1483 := aux_lem_16355 D K
  fld_2624 := aux_lem_1138 D K
  fld_441 := aux_lem_31470 D K
  fld_1829 := aux_sym_5181
  comp_eq := aux_eq_lem_7748 D K
  sheaf_list_fld := h_step_52795

end AuxNs5119

abbrev AuxNs6100 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], AuxNs5119 k Y p → AuxStruct71 Y

abbrev schemeDef_290 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], AuxNs5119 k Y p

def AuxNs6100.auxDef_6318 (R : AuxNs6100.{u}) (S : schemeDef_290.{u}) :
    AuxNs2866.{u} :=
  fun k _ _ Y p _ _ _ _ => R k Y p (S k Y p)

@[simp]
theorem AuxNs6100.eq_of_scheme_lem_442 (R : AuxNs6100.{u}) (S : schemeDef_290.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    R.auxDef_6318 S k Y p = R k Y p (S k Y p) := rfl

def AuxNs6100.schemeDef_70 (R : AuxNs6100.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : AuxNs5119 k Y p) (i : ℕ),
    i < (R k Y p D).length → (R k Y p D).center i ≠ ⊤

def AuxNs6100.schemeDef_13 (R : AuxNs6100.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : AuxNs5119 k Y p) (D' : AuxNs5119 k Y' p')
    (φ : D'.aux_sym_2645 ⟶ D.aux_sym_2645) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y),
    φ ≫ D.aux_sym_4708 = D'.aux_sym_4708 →
    IsPullback D'.emb ψ φ D.emb →
    AuxNs3978 ψ (R k Y' p' D') (R k Y p D)

def AuxNs6100.schemeDef_259 (R : AuxNs6100.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : AuxNs5119 k Y p) (K : Type u) [Field K]
    [CharZero K] [Algebra k K] [AlgebraicGeometry.IsReduced (aux_sym_125 p K)]
    (aux_sym_5181 : AuxNs2963 (D.auxDef_6768 K).ker)
    (h_step_52795 : AuxNs918 (schemeDef_229 D.aux_sym_4708 K)
      ([] : List (aux_sym_125 D.aux_sym_4708 K).IdealSheafData)),
    haveI : AlgebraicGeometry.IsAffine (aux_sym_125 p K) := of_scheme_lem_26 p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (schemeDef_229 p K) :=
      of_scheme_lem_296 p K
    haveI : AlgebraicGeometry.QuasiCompact (schemeDef_229 p K) :=
      of_scheme_lem_413 p K
    AuxNs1146 (schemeDef_148 p K)
      (R K (aux_sym_125 p K) (schemeDef_229 p K) (D.sheafListDef_12 K aux_sym_5181 h_step_52795))
      (R k Y p D)

end AuxNs6572

end
