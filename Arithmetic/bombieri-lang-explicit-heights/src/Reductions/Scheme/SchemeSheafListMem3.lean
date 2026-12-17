import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Ideal.IdealFinsetSumEq
import Reductions.Scheme.SchemeSheafMvpolyEq2

universe u

open AlgebraicGeometry CategoryTheory

namespace AuxNs6572

private theorem list_mem_lem_9 : ∀ (l : List ℕ) (w : ℕ), w ∈ l → w ∣ l.foldr Nat.lcm 1
  | [], w, h => absurd h (by simp)
  | (a :: l), w, h => by
      show w ∣ Nat.lcm a (l.foldr Nat.lcm 1)
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact Nat.dvd_lcm_left _ _
      · exact dvd_trans (list_mem_lem_9 l w h) (Nat.dvd_lcm_right _ _)

theorem aux_lem_4816 (m w : ℕ) (hw : 1 ≤ w) (h_step_31256 : w ≤ m) : w ∣ listDef_53 m :=
  list_mem_lem_9 _ w (List.mem_range'_1.mpr ⟨hw, by omega⟩)

private theorem list_lt_lem_6 :
    ∀ (n s : ℕ), 0 < s → 0 < (List.range' s n).foldr Nat.lcm 1
  | 0, s, _ => Nat.one_pos
  | (n + 1), s, hs => by
      have h := list_lt_lem_6 n (s + 1) (by omega)
      show 0 < Nat.lcm s ((List.range' (s + 1) n).foldr Nat.lcm 1)
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

theorem aux_lt_lem_1152 (m : ℕ) : 0 < listDef_53 m :=
  list_lt_lem_6 m 1 Nat.one_pos

private theorem aux_le_lem_1081 {a : ℕ∞} {s : ℕ}
    (h : ¬ (((s + 1 : ℕ)) : ℕ∞) ≤ a) : a ≤ (s : ℕ∞) := by
  rcases eq_or_ne a ⊤ with rfl | aux_sym_8036
  · exact absurd le_top h
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp aux_sym_8036
    have hn : ¬ (s + 1 ≤ n) := fun hh => h (by exact_mod_cast hh)
    have hns : n ≤ s := by omega
    exact_mod_cast hns

theorem aux_sym_8759 : schemeSheafDef_61.{u} := by
  intro k hk hchar h_step_16721 X p hsmooth hft I m hm hmax r t ht
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, of_scheme_sheaf_lem_211, of_scheme_sheaf_lem_211,
    of_scheme_sheaf_lem_211]
  exact @eq_of_ideal_lem_52 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U) m (listDef_53 m)
    (aux_lt_lem_1152 m) (fun w hw1 aux_sym_5848 => aux_lem_4816 m w hw1 aux_sym_5848) r t ht

theorem aux_sym_6555 : schemeSheafDef_44.{u} := by
  intro k hk hchar h_step_16721 X p hsmooth hft I m hm hmax r hr j hj
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, of_scheme_sheaf_lem_211, of_scheme_sheaf_lem_211]
  exact @eq_of_ideal_lem_35 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U) m (listDef_53 m)
    (aux_lt_lem_1152 m) (fun w hw1 aux_sym_5848 => aux_lem_4816 m w hw1 aux_sym_5848) r hr j hj

theorem aux_sym_1294 : schemeSheafDef_12.{u} := by
  intro k hk hchar h_step_16721 X p hsmooth hft I m hm hmax r hr i hi
  refine Scheme.IdealSheafData.le_def.mpr ?_
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Pi.pow_apply, of_scheme_sheaf_lem_181, of_scheme_sheaf_lem_211]
  exact @le_of_ideal_lem_65 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U) m
    (listDef_53 m) (aux_lt_lem_1152 m) (fun w hw1 aux_sym_5848 => aux_lem_4816 m w hw1 aux_sym_5848) r hr i hi

theorem aux_sym_3536 : AuxNs1650.{u} := by
  intro k hk hchar h_step_16721 X p hsmooth hft I m hm hmax s hs
  have hC := aux_sym_8083 k X p I m hm hmax s hs
  refine ⟨?_, ?_⟩
  · have hA := eq_of_scheme_sheaf_lem_42 k p (schemeSheafFinsetDef_3 k p I m s) hs
    have hB := eq_of_scheme_sheaf_lem_42 k p I hm
    rw [← hA, hC]
    exact hB
  · intro x
    have h_step_36292 : aux_sym_9990 I x ≤ (m : ℕ∞) := hmax.aux_sym_10154 x
    have hx2 : x ∉ aux_sym_2398 I (m + 1) := by
      rw [iff_of_sheaf_lem_16]
      intro hcon
      have hle := le_trans hcon h_step_36292
      have hmm : m + 1 ≤ m := by exact_mod_cast hle
      omega
    have hcs : aux_sym_2398 (schemeSheafDef_58 k p (m - 1) I) ((m + 1) - (m - 1))
        = aux_sym_2398 I (m + 1) := eq_of_scheme_sheaf_lem_209 k p I (by omega)
    have ha : ¬ (((2 : ℕ) : ℕ∞) ≤ aux_sym_9990 (schemeSheafDef_58 k p (m - 1) I) x) := by
      rw [← iff_of_sheaf_lem_16]
      have h2 : (2 : ℕ) = (m + 1) - (m - 1) := by omega
      rw [h2, hcs]
      exact hx2
    refine aux_le_lem_1081 ?_
    intro hcon
    have he : 2 + (s - 1) = s + 1 := by omega
    have h1 : (((2 + (s - 1) : ℕ)) : ℕ∞) ≤ aux_sym_9990 (schemeSheafFinsetDef_3 k p I m s) x := by
      rw [he]
      exact hcon
    have h2 := le_of_scheme_sheaf_lem_92 k p (schemeSheafFinsetDef_3 k p I m s) x 2 (s - 1) h1
    rw [hC] at h2
    exact ha h2

end AuxNs6572
