import Mathlib
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheaf5

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AuxNs6572

variable (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
  (I : X.IdealSheafData) (m : ℕ)

theorem aux_sym_6688
    (h : AuxNs2537 k p I m) (x : X) :
    aux_sym_9990 I x = 0 ∨ (m : ℕ∞) ≤ aux_sym_9990 I x := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · right
    simp
  have hm1 : 1 ≤ m := hpos
  by_cases h0 : aux_sym_9990 I x = 0
  · exact Or.inl h0
  right
  have hlt : m - 1 < m := by omega
  have hle : schemeSheafDef_58 k p (m - 1) I ^ m ≤ I ^ (m - (m - 1)) :=
    AuxNs2537.aux_sym_32 k p h hlt
  have hsub : m - (m - 1) = 1 := by omega
  rw [hsub, pow_one] at hle
  have h_step_26621 : aux_sym_9990 I x ≤ aux_sym_9990 (schemeSheafDef_58 k p (m - 1) I ^ m) x :=
    le_of_sheaf_lem_17 hle x
  rw [eq_of_scheme_sheaf_lem_332 k p (schemeSheafDef_58 k p (m - 1) I) m x] at h_step_26621
  have aux_sym_8036 : aux_sym_9990 (schemeSheafDef_58 k p (m - 1) I) x ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h_step_26621
    exact h0 (le_antisymm h_step_26621 (by exact zero_le))
  have hmem : x ∈ (schemeSheafDef_58 k p (m - 1) I).support := by
    by_contra hc
    exact aux_sym_8036 ((iff_of_sheaf_lem_6 _ x).mpr hc)
  have heq := eq_of_scheme_sheaf_lem_42 k p I hm1
  have hx : x ∈ aux_sym_2398 I m := by
    rw [← heq]
    exact hmem
  exact (iff_of_sheaf_lem_16 I m x).mp hx

theorem aux_eq_lem_10489
    (h : AuxNs2537 k p I m) (hm : 1 ≤ m) :
    aux_sym_2398 I m = aux_sym_2398 I 1 := by
  apply Set.Subset.antisymm
  · exact subset_of_sheaf_lem_2 I hm
  · intro x hx
    rw [iff_of_sheaf_lem_16] at hx ⊢
    rcases aux_sym_6688 k p I m h x with h0 | h0
    · rw [h0] at hx
      simp at hx
    · exact h0

theorem aux_eq_lem_5882
    (h : AuxNs2537 k p I m) (hm : 1 ≤ m) :
    aux_sym_2398 I m = (I.support : Set X) := by
  ext x
  rw [iff_of_sheaf_lem_16]
  constructor
  · intro hx
    have h1 : (1 : ℕ∞) ≤ aux_sym_9990 I x := le_trans (by exact_mod_cast hm) hx
    exact (iff_of_sheaf_lem_11 I x).mp h1
  · intro hx
    have hx' : x ∈ I.support := hx
    have aux_sym_8036 : aux_sym_9990 I x ≠ 0 := fun h0 =>
      (iff_of_sheaf_lem_6 I x).mp h0 hx'
    rcases aux_sym_6688 k p I m h x with h0 | h0
    · exact absurd h0 aux_sym_8036
    · exact h0

theorem aux_le_lem_8339
    (h : AuxNs2537 k p I m) {x : X} (hx : x ∈ I.support) :
    (m : ℕ∞) ≤ aux_sym_9990 I x := by
  rcases aux_sym_6688 k p I m h x with h0 | h0
  · exact absurd ((iff_of_sheaf_lem_6 I x).mp h0) (by exact fun hc => hc hx)
  · exact h0

theorem aux_mem_lem_2266
    (h : AuxNs2537 k p I m) {x : X} (hx : x ∈ I.support) :
    x ∈ aux_sym_2398 I m :=
  (iff_of_sheaf_lem_16 I m x).mpr (aux_le_lem_8339 k p I m h hx)

theorem aux_subset_lem_208
    (h : AuxNs2537 k p I m) :
    (I.support : Set X) ⊆ aux_sym_2398 I m :=
  fun _ hx => aux_mem_lem_2266 k p I m h hx

end AuxNs6572
