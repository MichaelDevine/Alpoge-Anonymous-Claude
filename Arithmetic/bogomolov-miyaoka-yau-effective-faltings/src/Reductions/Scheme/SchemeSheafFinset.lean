import Mathlib
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeISupMem
import Reductions.Derivation.DerivationKaehlerSubmoduleMem
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open AlgebraicGeometry CategoryTheory

namespace AuxNs6572

variable {X : Scheme.{u}}

def sheafDef_27 (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ x : X, aux_sym_9990 I x ≤ (m : ℕ∞)

theorem iff_of_sheaf_lem_2 (I : X.IdealSheafData) (m : ℕ) :
    sheafDef_27 I m ↔ ∀ x : X, aux_sym_9990 I x ≤ (m : ℕ∞) := Iff.rfl

structure SheafStruct (I : X.IdealSheafData) (m : ℕ) : Prop where
  aux_sym_10154 : sheafDef_27 I m
  fld_1585 : (aux_sym_2398 I m).Nonempty

def listDef_53 (m : ℕ) : ℕ := (List.range' 1 m).foldr Nat.lcm 1

theorem list_eq_lem_38 (m : ℕ) : listDef_53 m = (List.range' 1 m).foldr Nat.lcm 1 := rfl

theorem aux_eq_lem_9654 : listDef_53 1 = 1 := rfl

def auxDef_11915 (m : ℕ) : ℕ := if m ≤ 1 then 1 else (m - 1) * listDef_53 m

theorem aux_eq_lem_9464 {m : ℕ} (h : m ≤ 1) : auxDef_11915 m = 1 := by
  show (if m ≤ 1 then 1 else (m - 1) * listDef_53 m) = 1
  exact if_pos h

theorem aux_eq_lem_12268 {m : ℕ} (h : 2 ≤ m) : auxDef_11915 m = (m - 1) * listDef_53 m := by
  show (if m ≤ 1 then 1 else (m - 1) * listDef_53 m) = (m - 1) * listDef_53 m
  exact if_neg (by omega)

theorem aux_eq_lem_10377 : auxDef_11915 1 = 1 := aux_eq_lem_9464 le_rfl

noncomputable def schemeSheafFinsetDef_3 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) : X.IdealSheafData :=
  ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
    ((List.range m).map (fun j => schemeSheafDef_58 k p j I ^ (c.1 j))).prod

theorem finset_list_le_of_scheme_lem (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) :
    schemeSheafFinsetDef_3 k p I m s =
      ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
        ((List.range m).map (fun j => schemeSheafDef_58 k p j I ^ (c.1 j))).prod := rfl

noncomputable def schemeSheafDef_39 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : X.IdealSheafData :=
  schemeSheafFinsetDef_3 k p I m (auxDef_11915 m)

theorem eq_of_scheme_sheaf_lem_143 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : schemeSheafDef_39 k p I m = schemeSheafFinsetDef_3 k p I m (auxDef_11915 m) := rfl

def schemeSheafDef_18 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → SheafStruct I m →
    ∀ s : ℕ, schemeSheafFinsetDef_3 k p I m (s + 1) ≤ schemeSheafFinsetDef_3 k p I m s

def schemeSheafDef_46 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → SheafStruct I m →
    ∀ s t : ℕ, schemeSheafFinsetDef_3 k p I m s * schemeSheafFinsetDef_3 k p I m t ≤ schemeSheafFinsetDef_3 k p I m (s + t)

def schemeSheafDef_36 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → SheafStruct I m →
    ∀ s : ℕ, schemeSheafDef_53 k p (schemeSheafFinsetDef_3 k p I m (s + 1)) = schemeSheafFinsetDef_3 k p I m s

def schemeSheafDef_10 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → SheafStruct I m →
    ∀ s : ℕ, 1 ≤ s →
      schemeSheafDef_58 k p (s - 1) (schemeSheafFinsetDef_3 k p I m s) =
        schemeSheafDef_58 k p (m - 1) I

def schemeSheafDef_43 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → SheafStruct I m →
    ∀ s : ℕ, 1 ≤ s →
      schemeSheafDef_58 k p (s - 1) (schemeSheafFinsetDef_3 k p I m s) *
          schemeSheafDef_53 k p (schemeSheafFinsetDef_3 k p I m s) ≤ schemeSheafFinsetDef_3 k p I m s

def schemeSheafDef_61 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → SheafStruct I m →
    ∀ r t : ℕ, (m - 1) * listDef_53 m ≤ t →
      schemeSheafFinsetDef_3 k p I m (r * listDef_53 m) * schemeSheafFinsetDef_3 k p I m t =
        schemeSheafFinsetDef_3 k p I m (r * listDef_53 m + t)

def schemeSheafDef_44 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → SheafStruct I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ j : ℕ, 1 ≤ j →
      schemeSheafFinsetDef_3 k p I m (r * listDef_53 m) ^ j = schemeSheafFinsetDef_3 k p I m (j * (r * listDef_53 m))

def schemeSheafDef_12 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → SheafStruct I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ i : ℕ, i < r * listDef_53 m →
      schemeSheafDef_58 k p i (schemeSheafFinsetDef_3 k p I m (r * listDef_53 m)) ^ (r * listDef_53 m) ≤
        schemeSheafFinsetDef_3 k p I m (r * listDef_53 m) ^ (r * listDef_53 m - i)

def AuxNs1650 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → SheafStruct I m →
    ∀ s : ℕ, 1 ≤ s →
      aux_sym_2398 (schemeSheafFinsetDef_3 k p I m s) s = aux_sym_2398 I m ∧ sheafDef_27 (schemeSheafFinsetDef_3 k p I m s) s

theorem AuxNs1650.apply (h : AuxNs1650.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : SheafStruct I m) (s : ℕ) (hs : 1 ≤ s) :
    aux_sym_2398 (schemeSheafFinsetDef_3 k p I m s) s = aux_sym_2398 I m ∧ sheafDef_27 (schemeSheafFinsetDef_3 k p I m s) s :=
  h k X p I m hm hmax s hs

theorem AuxNs1650.eq_of_scheme_sheaf_lem_249 (h : AuxNs1650.{u}) (k : Type u)
    [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : SheafStruct I m) (s : ℕ) (hs : 1 ≤ s) :
    aux_sym_2398 (schemeSheafFinsetDef_3 k p I m s) s = aux_sym_2398 I m :=
  (h k X p I m hm hmax s hs).1

theorem AuxNs1650.aux_sym_10154 (h : AuxNs1650.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : SheafStruct I m) (s : ℕ) (hs : 1 ≤ s) :
    sheafDef_27 (schemeSheafFinsetDef_3 k p I m s) s :=
  (h k X p I m hm hmax s hs).2

def schemeSheafListDef_26 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → SheafStruct I m →
    ∀ s : ℕ, 1 ≤ s → ∀ J : X.IdealSheafData, I ^ s ≤ J → J ≤ schemeSheafFinsetDef_3 k p I m (m * s) →
      ∀ (E : List X.IdealSheafData) (d : AuxStruct155 X),
        (d.AuxNs5738 p I m E ↔ d.AuxNs5738 p J (m * s) E) ∧
        (d.AuxNs5738 p I m E → ∀ i : ℕ, i ≤ d.length →
          aux_sym_2398 (d.schemeSheafComapDef_4 J (m * s) i) (m * s) = aux_sym_2398 (d.schemeSheafComapDef_4 I m i) m)

def schemeSheafListDef_16 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → SheafStruct I m →
    ∀ (E : List X.IdealSheafData) (d : AuxStruct155 X),
      (d.AuxNs5738 p I m E ↔ d.AuxNs5738 p (schemeSheafDef_39 k p I m) (auxDef_11915 m) E) ∧
      (d.AuxNs5738 p I m E → ∀ i : ℕ, i ≤ d.length →
        aux_sym_2398 (d.schemeSheafComapDef_4 (schemeSheafDef_39 k p I m) (auxDef_11915 m) i) (auxDef_11915 m) =
          aux_sym_2398 (d.schemeSheafComapDef_4 I m i) m) ∧
      (schemeSheafDef_58 k p (auxDef_11915 m - 1) (schemeSheafDef_39 k p I m) *
          schemeSheafDef_53 k p (schemeSheafDef_39 k p I m) ≤ schemeSheafDef_39 k p I m) ∧
      (∀ i : ℕ, i < auxDef_11915 m →
        schemeSheafDef_58 k p i (schemeSheafDef_39 k p I m) ^ auxDef_11915 m ≤
          schemeSheafDef_39 k p I m ^ (auxDef_11915 m - i))

structure AuxStruct39 : Prop where
  aux_sym_7664 : schemeSheafListDef_16.{u}
  aux_sym_1273 : schemeSheafDef_18.{u}
  aux_sym_3830 : schemeSheafDef_46.{u}
  aux_sym_7929 : schemeSheafDef_36.{u}
  aux_sym_8083 : schemeSheafDef_10.{u}
  aux_sym_9565 : schemeSheafDef_43.{u}
  aux_sym_8759 : schemeSheafDef_61.{u}
  aux_sym_6555 : schemeSheafDef_44.{u}
  aux_sym_1294 : schemeSheafDef_12.{u}
  aux_sym_3536 : AuxNs1650.{u}
  aux_sym_9574 : schemeSheafListDef_26.{u}

end AuxNs6572
