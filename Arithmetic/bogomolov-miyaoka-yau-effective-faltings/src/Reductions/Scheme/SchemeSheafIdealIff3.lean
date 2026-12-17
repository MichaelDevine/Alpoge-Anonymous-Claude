import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq8
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

private theorem aux_iff_lem_814 (a : ℕ∞) (m : ℕ) :
    a ≤ (m : ℕ∞) ↔ ¬ ((m + 1 : ℕ) : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top =>
      refine iff_of_false ?_ ?_
      · intro h
        have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans le_top h
        have h2 : m + 1 ≤ m := by exact_mod_cast h1
        omega
      · exact fun h => h le_top
  | coe n =>
      constructor
      · intro h h'
        have h1 : n ≤ m := by exact_mod_cast h
        have h2 : m + 1 ≤ n := by exact_mod_cast h'
        omega
      · intro h
        have h2 : n ≤ m := by
          by_contra hc
          exact h (by exact_mod_cast (by omega : m + 1 ≤ n))
        exact_mod_cast h2

theorem iff_of_scheme_sheaf_lem_35 {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ)
    (x : X) :
    aux_sym_9990 I x ≤ (m : ℕ∞) ↔ x ∉ aux_sym_2398 I (m + 1) := by
  rw [iff_of_sheaf_lem_16]
  exact aux_iff_lem_814 (aux_sym_9990 I x) m

theorem iff_of_scheme_sheaf_lem_3 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (x : X) :
    x ∉ (schemeSheafDef_58 k p m I).support ↔ aux_sym_9990 I x ≤ (m : ℕ∞) := by
  have h0 := eq_of_scheme_sheaf_lem_42 k p I (m := m + 1) (hm := by omega)
  rw [Nat.add_sub_cancel] at h0
  have hiff : x ∈ (schemeSheafDef_58 k p m I).support ↔ x ∈ aux_sym_2398 I (m + 1) := by
    rw [← SetLike.mem_coe, h0]
  rw [iff_of_scheme_sheaf_lem_35, hiff]

theorem iff_of_scheme_sheaf_lem_40 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (x : X) :
    sheafIdealDef (schemeSheafDef_58 k p m I) x = ⊤ ↔ aux_sym_9990 I x ≤ (m : ℕ∞) := by
  rw [← iff_of_scheme_sheaf_lem_3 k p I m x,
    iff_of_sheaf_lem_13]
  simp

theorem le_of_scheme_sheaf_lem_101 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : aux_sym_9990 I z ≤ (m : ℕ∞)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    aux_sym_9990 (sheafComapDef_6 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) := by
  subst hx₁
  have aux_sym_4595 : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 aux_sym_5944 hπ
  have h1 : sheafIdealDef (schemeSheafDef_58 k p m I) (π.base x₁) = ⊤ :=
    (iff_of_scheme_sheaf_lem_40 k p I m (π.base x₁)).2 hz
  have h2 : (schemeSheafDef_58 k p m I).comap π ≤
      schemeSheafComapDef_21 π Z ^ (m - m) *
        schemeSheafDef_58 k (π ≫ p) m (sheafComapDef_6 π Z I m hπ hI) :=
    of_scheme_sheaf_lem_293 k p π Z E aux_sym_5944 hπ I m hI m le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h2
  have h3 : sheafIdealDef ((schemeSheafDef_58 k p m I).comap π) x₁ = ⊤ := by
    rw [comap_of_scheme_sheaf_lem_79, h1, Ideal.map_top]
  have h4 := le_of_sheaf_lem_7 h2 x₁
  rw [h3, top_le_iff] at h4
  exact (iff_of_scheme_sheaf_lem_40 k (π ≫ p)
    (sheafComapDef_6 π Z I m hπ hI) m x₁).1 h4

theorem le_of_scheme_sheaf_lem_39 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (x₁ : X₁) (hx₁ : aux_sym_9990 I (π.base x₁) ≤ (m : ℕ∞)) :
    aux_sym_9990 (sheafComapDef_6 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  le_of_scheme_sheaf_lem_101 k p π Z E aux_sym_5944 hπ I m hI (π.base x₁) hx₁ x₁ rfl

theorem le_of_scheme_sheaf_lem_74 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ¬ (((m + 1 : ℕ) : ℕ∞) ≤ aux_sym_9990 I z)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    aux_sym_9990 (sheafComapDef_6 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  le_of_scheme_sheaf_lem_101 k p π Z E aux_sym_5944 hπ I m hI z
    ((iff_of_scheme_sheaf_lem_35 I m z).2 hz) x₁ hx₁

theorem le_of_scheme_sheaf_lem_27 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ∀ᶠ y in nhds z, aux_sym_9990 I y ≤ (m : ℕ∞)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    aux_sym_9990 (sheafComapDef_6 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  le_of_scheme_sheaf_lem_101 k p π Z E aux_sym_5944 hπ I m hI z hz.self_of_nhds x₁ hx₁

theorem le_of_scheme_sheaf_lem_48 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (h : ∀ x : X, aux_sym_9990 I x ≤ (m : ℕ∞)) (x₁ : X₁) :
    aux_sym_9990 (sheafComapDef_6 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  le_of_scheme_sheaf_lem_101 k p π Z E aux_sym_5944 hπ I m hI (π.base x₁) (h (π.base x₁)) x₁ rfl

theorem subset_of_scheme_sheaf_lem_3 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) :
    aux_sym_2398 (sheafComapDef_6 π Z I m hπ hI) (m + 1) ⊆
      ⇑π.base ⁻¹' aux_sym_2398 I (m + 1) := by
  intro x₁ hx₁
  by_contra hz
  rw [Set.mem_preimage, iff_of_sheaf_lem_16] at hz
  have h := le_of_scheme_sheaf_lem_74 k p π Z E aux_sym_5944 hπ I m hI
    (π.base x₁) hz x₁ rfl
  rw [iff_of_sheaf_lem_16] at hx₁
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans hx₁ h
  have hcontra : m + 1 ≤ m := by exact_mod_cast hle
  omega

theorem eq_of_scheme_sheaf_lem_91 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (h : aux_sym_2398 I (m + 1) = (∅ : Set X)) :
    aux_sym_2398 (sheafComapDef_6 π Z I m hπ hI) (m + 1) = (∅ : Set X₁) := by
  apply Set.eq_empty_of_subset_empty
  intro x₁ hx₁
  have hx' := subset_of_scheme_sheaf_lem_3 k p π Z E aux_sym_5944 hπ I m hI hx₁
  rw [h, Set.preimage_empty] at hx'
  exact hx'

end AuxNs6572
