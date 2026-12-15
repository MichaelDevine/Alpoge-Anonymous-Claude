import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.CombinatoricsGraph.SchemesCurvesNs936BalancedCombinatoricsGraphEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart13

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemesCurvesNs936

private theorem schemes_curves_dvd_of_abs_lem : ∀ (l : List ℕ) (w : ℕ), w ∈ l → w ∣ l.foldr Nat.lcm 1
  | [], w, h => absurd h (by simp)
  | (a :: l), w, h => by
      show w ∣ Nat.lcm a (l.foldr Nat.lcm 1)
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact Nat.dvd_lcm_left _ _
      · exact dvd_trans (schemes_curves_dvd_of_abs_lem l w h) (Nat.dvd_lcm_right _ _)

theorem abs_lt_lem_90 (m w : ℕ) (hw : 1 ≤ w) (h_lt_hyp_1256 : w ≤ m) : w ∣ schemesCurvesDef_484 m :=
  schemes_curves_dvd_of_abs_lem _ w (List.mem_range'_1.mpr ⟨hw, by omega⟩)

private theorem abs_lt_lem_242 :
    ∀ (n s : ℕ), 0 < s → 0 < (List.range' s n).foldr Nat.lcm 1
  | 0, s, _ => Nat.one_pos
  | (n + 1), s, hs => by
      have h := abs_lt_lem_242 n (s + 1) (by omega)
      show 0 < Nat.lcm s ((List.range' (s + 1) n).foldr Nat.lcm 1)
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

theorem schemes_curves_le_lem_400 (m : ℕ) : 0 < schemesCurvesDef_484 m :=
  abs_lt_lem_242 m 1 Nat.one_pos

private theorem schemes_curves_le_lem_44 {a : ℕ∞} {s : ℕ}
    (h : ¬ (((s + 1 : ℕ)) : ℕ∞) ≤ a) : a ≤ (s : ℕ∞) := by
  rcases eq_or_ne a ⊤ with rfl | coeff_ne_zero_of_val_lem
  · exact absurd le_top h
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp coeff_ne_zero_of_val_lem
    have hn : ¬ (s + 1 ≤ n) := fun hh => h (by exact_mod_cast hh)
    have hns : n ≤ s := by omega
    exact_mod_cast hns

theorem ideal_scheme_eq_lem_58 : IdealSchemeStruct40.{u} := by
  intro k hk hchar h_step_hyp_18930 X p hsmooth hft I m hm hmax r t ht
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, schemes_curves_eq_of_ideal_scheme_lem_776, schemes_curves_eq_of_ideal_scheme_lem_776,
    schemes_curves_eq_of_ideal_scheme_lem_776]
  exact @combinatorics_graph_eq_of_ideal_lem_4 k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U) m (schemesCurvesDef_484 m)
    (schemes_curves_le_lem_400 m) (fun w hw1 core_arithmetic_exists_lem_718 => abs_lt_lem_90 m w hw1 core_arithmetic_exists_lem_718) r t ht

theorem ideal_scheme_eq_lem_46 : IdealSchemeStruct28.{u} := by
  intro k hk hchar h_step_hyp_18930 X p hsmooth hft I m hm hmax r hr j hj
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, schemes_curves_eq_of_ideal_scheme_lem_776, schemes_curves_eq_of_ideal_scheme_lem_776]
  exact @combinatorics_graph_eq_of_ideal_lem_2 k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U) m (schemesCurvesDef_484 m)
    (schemes_curves_le_lem_400 m) (fun w hw1 core_arithmetic_exists_lem_718 => abs_lt_lem_90 m w hw1 core_arithmetic_exists_lem_718) r hr j hj

theorem ideal_scheme_eq_lem_2 : IdealSchemeStruct4.{u} := by
  intro k hk hchar h_step_hyp_18930 X p hsmooth hft I m hm hmax r hr i hi
  refine Scheme.IdealSheafData.le_def.mpr ?_
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Pi.pow_apply, schemes_curves_eq_of_ideal_scheme_lem_632, schemes_curves_eq_of_ideal_scheme_lem_776]
  exact @combinatorics_graph_le_of_ideal_lem k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U) m
    (schemesCurvesDef_484 m) (schemes_curves_le_lem_400 m) (fun w hw1 core_arithmetic_exists_lem_718 => abs_lt_lem_90 m w hw1 core_arithmetic_exists_lem_718) r hr i hi

theorem schemes_curves_eq_lem_1250 : SchemesCurvesNs236.{u} := by
  intro k hk hchar h_step_hyp_18930 X p hsmooth hft I m hm hmax s hs
  have hC := schemes_curves_eq_lem_2986 k X p I m hm hmax s hs
  refine ⟨?_, ?_⟩
  · have hA := supp_eq_of_ideal_scheme_lem_4 k p (idealIdealSchemeDef_10 k p I m s) hs
    have hB := supp_eq_of_ideal_scheme_lem_4 k p I hm
    rw [← hA, hC]
    exact hB
  · intro x
    have h_le_hyp_10178 : idealIdealDef_62 I x ≤ (m : ℕ∞) := hmax.schemes_curves_prop_of_ideal_scheme_lem_544 x
    have hx2 : x ∉ IsIdealAbsIdealIffPred2 I (m + 1) := by
      rw [schemes_curves_iff_of_ideal_lem_38]
      intro hcon
      have hle := le_trans hcon h_le_hyp_10178
      have hmm : m + 1 ≤ m := by exact_mod_cast hle
      omega
    have hcs : IsIdealAbsIdealIffPred2 (idealAbsDef_28 k p (m - 1) I) ((m + 1) - (m - 1))
        = IsIdealAbsIdealIffPred2 I (m + 1) := schemes_curves_eq_of_ideal_scheme_lem_612 k p I (by omega)
    have ha : ¬ (((2 : ℕ) : ℕ∞) ≤ idealIdealDef_62 (idealAbsDef_28 k p (m - 1) I) x) := by
      rw [← schemes_curves_iff_of_ideal_lem_38]
      have h2 : (2 : ℕ) = (m + 1) - (m - 1) := by omega
      rw [h2, hcs]
      exact hx2
    refine schemes_curves_le_lem_44 ?_
    intro hcon
    have he : 2 + (s - 1) = s + 1 := by omega
    have h1 : (((2 + (s - 1) : ℕ)) : ℕ∞) ≤ idealIdealDef_62 (idealIdealSchemeDef_10 k p I m s) x := by
      rw [he]
      exact hcon
    have h2 := schemes_curves_le_of_ideal_scheme_lem_174 k p (idealIdealSchemeDef_10 k p I m s) x 2 (s - 1) h1
    rw [hC] at h2
    exact ha h2

end SchemesCurvesNs936
