import Mathlib
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafFinset

universe u v w

open AlgebraicGeometry CategoryTheory

namespace AuxNs6572

private theorem list_prod_eq_lem_5 {M : Type u} [CommMonoid M] (f : ℕ → M) (c d : ℕ → ℕ) :
    ∀ L : List ℕ, ((L.map fun j => f j ^ c j).prod * (L.map fun j => f j ^ d j).prod)
      = (L.map fun j => f j ^ (c j + d j)).prod := by
  intro L
  rw [← List.prod_map_mul]
  simp [pow_add]

private theorem i_sup_eq_of_scheme_sheaf_lem_2 {X : Scheme.{u}} {ι : Type v} (f : ι → X.IdealSheafData)
    (U : X.affineOpens) : (⨆ i, f i).ideal U = ⨆ i, (f i).ideal U := by simp

private theorem i_sup_le_of_scheme_sheaf_lem_3 {X : Scheme.{u}} {ι : Type v} {κ : Type w}
    (f : ι → X.IdealSheafData) (g : κ → X.IdealSheafData) (h : X.IdealSheafData)
    (H : ∀ i j, f i * g j ≤ h) : (⨆ i, f i) * (⨆ j, g j) ≤ h := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  show (⨆ i, f i).ideal U * (⨆ j, g j).ideal U ≤ h.ideal U
  rw [i_sup_eq_of_scheme_sheaf_lem_2, i_sup_eq_of_scheme_sheaf_lem_2, Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  exact Scheme.IdealSheafData.le_def.mp (H i j) U

private theorem le_of_scheme_sheaf_lem_84 {X : Scheme.{u}} {a b c d : X.IdealSheafData}
    (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  show a.ideal U * c.ideal U ≤ b.ideal U * d.ideal U
  exact Ideal.mul_mono (Scheme.IdealSheafData.le_def.mp h1 U)
    (Scheme.IdealSheafData.le_def.mp h2 U)

theorem aux_sym_1273 : schemeSheafDef_18.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s
  rw [finset_list_le_of_scheme_lem, finset_list_le_of_scheme_lem]
  refine iSup_le fun c => ?_
  exact le_iSup_of_le ⟨c.1, le_trans (Nat.le_succ s) c.2⟩ le_rfl

theorem aux_sym_3830 : schemeSheafDef_46.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s t
  rw [finset_list_le_of_scheme_lem, finset_list_le_of_scheme_lem, finset_list_le_of_scheme_lem]
  refine i_sup_le_of_scheme_sheaf_lem_3 _ _ _ fun c d => ?_
  refine le_iSup_of_le ⟨fun j => c.1 j + d.1 j, ?_⟩ (le_of_eq ?_)
  · show s + t ≤ ∑ j ∈ Finset.range m, (m - j) * (c.1 j + d.1 j)
    have hsum : ∑ j ∈ Finset.range m, (m - j) * (c.1 j + d.1 j)
        = (∑ j ∈ Finset.range m, (m - j) * c.1 j) + ∑ j ∈ Finset.range m, (m - j) * d.1 j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Nat.mul_add _ _ _
    have h1 := c.2
    have h2 := d.2
    omega
  · exact list_prod_eq_lem_5 (fun j => schemeSheafDef_58 k p j I) c.1 d.1 (List.range m)

theorem le_of_scheme_sheaf_lem_83 (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hI : SheafStruct I m) (s j : ℕ) (hj : 1 ≤ j) :
    schemeSheafFinsetDef_3 k p I m s ^ j ≤ schemeSheafFinsetDef_3 k p I m (j * s) := by
  induction j, hj using Nat.le_induction with
  | base => exact le_of_eq (by rw [pow_one, one_mul])
  | succ n _ ih =>
      calc schemeSheafFinsetDef_3 k p I m s ^ (n + 1)
          = schemeSheafFinsetDef_3 k p I m s ^ n * schemeSheafFinsetDef_3 k p I m s := pow_succ _ _
        _ ≤ schemeSheafFinsetDef_3 k p I m (n * s) * schemeSheafFinsetDef_3 k p I m s :=
            le_of_scheme_sheaf_lem_84 ih le_rfl
        _ ≤ schemeSheafFinsetDef_3 k p I m (n * s + s) := aux_sym_3830 k X p I m hm hI (n * s) s
        _ = schemeSheafFinsetDef_3 k p I m ((n + 1) * s) := by rw [Nat.succ_mul]

theorem le_of_scheme_sheaf_lem_30 (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hI : SheafStruct I m) (r j : ℕ) (hj : 1 ≤ j) :
    schemeSheafFinsetDef_3 k p I m (r * listDef_53 m) ^ j ≤ schemeSheafFinsetDef_3 k p I m (j * (r * listDef_53 m)) :=
  le_of_scheme_sheaf_lem_83 k X p I m hm hI (r * listDef_53 m) j hj

end AuxNs6572
