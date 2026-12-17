import Mathlib
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Scheme.SchemeSheafKaehlerLe

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AuxNs6572

variable (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]

def AuxNs2537 (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ i < m, schemeSheafDef_58 k p i I ^ m ≤ I ^ (m - i)

theorem iff_of_sheaf_lem (I : X.IdealSheafData) (m : ℕ) :
    AuxNs2537 k p I m ↔ ∀ i < m, schemeSheafDef_58 k p i I ^ m ≤ I ^ (m - i) :=
  Iff.rfl

theorem AuxNs2537.aux_sym_32 {I : X.IdealSheafData} {m : ℕ} (h : AuxNs2537 k p I m)
    {i : ℕ} (hi : i < m) : schemeSheafDef_58 k p i I ^ m ≤ I ^ (m - i) :=
  h i hi

theorem of_sheaf_lem_11 {I : X.IdealSheafData} {m : ℕ}
    (h : ∀ i < m, schemeSheafDef_58 k p i I ^ m ≤ I ^ (m - i)) : AuxNs2537 k p I m :=
  h

theorem of_sheaf_lem_15 (I : X.IdealSheafData) : AuxNs2537 k p I 1 := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  have h : schemeSheafDef_58 k p 0 I = I := eq_of_scheme_sheaf_lem_14 k p I
  exact le_of_eq (by rw [h, Nat.sub_zero])

theorem of_sheaf_lem_20 (I : X.IdealSheafData) : AuxNs2537 k p I 0 := by
  intro i hi
  exact absurd hi (Nat.not_lt_zero i)

noncomputable def sheafDef_2 (I : X.IdealSheafData) (m : ℕ) : X.IdealSheafData :=
  schemeSheafDef_58 k p (m - 1) I

@[simp] theorem eq_of_sheaf_lem_46 (I : X.IdealSheafData) (m : ℕ) :
    sheafDef_2 k p I m = schemeSheafDef_58 k p (m - 1) I :=
  rfl

theorem eq_of_sheaf_lem_17 (I : X.IdealSheafData) : sheafDef_2 k p I 1 = I :=
  rfl

theorem of_sheaf_lem_38 (I : X.IdealSheafData) (m : ℕ) (U : X.affineOpens) :
    (sheafDef_2 k p I m).ideal U =
      @idealDef_43 k _ _ _ (schemeDef_172 k p U.1) (m - 1) (I.ideal U) :=
  of_scheme_sheaf_lem_181 k p (m - 1) I U

theorem le_of_sheaf_lem_18 {I J : X.IdealSheafData} (m : ℕ) (h : I ≤ J) :
    sheafDef_2 k p I m ≤ sheafDef_2 k p J m :=
  mono_of_scheme_lem_2 k p (m - 1) h

theorem le_of_sheaf_lem_12 (I : X.IdealSheafData) (m : ℕ) : I ≤ sheafDef_2 k p I m :=
  le_of_scheme_sheaf_lem_46 k p (m - 1) I

def AuxNs5816 (I : X.IdealSheafData) (m : ℕ) : Prop :=
  sheafDef_2 k p I m * schemeSheafDef_53 k p I ≤ I

theorem iff_of_sheaf_lem_7 (I : X.IdealSheafData) (m : ℕ) :
    AuxNs5816 k p I m ↔ sheafDef_2 k p I m * schemeSheafDef_53 k p I ≤ I :=
  Iff.rfl

theorem AuxNs5816.aux_sym_351 {I : X.IdealSheafData} {m : ℕ}
    (h : AuxNs5816 k p I m) : sheafDef_2 k p I m * schemeSheafDef_53 k p I ≤ I :=
  h

theorem of_sheaf_lem_30 {I : X.IdealSheafData} {m : ℕ}
    (h : sheafDef_2 k p I m * schemeSheafDef_53 k p I ≤ I) : AuxNs5816 k p I m :=
  h

end AuxNs6572
