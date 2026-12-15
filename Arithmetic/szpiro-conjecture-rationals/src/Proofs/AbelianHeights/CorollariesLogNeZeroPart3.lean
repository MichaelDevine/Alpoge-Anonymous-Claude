module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart126
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Northcott

namespace Corollaries

open Real Filter Topology WeierstrassCurve

private lemma log_ne_zero_lem_28 (A B : ℤ) : 0 ≤ logAbsDef A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma abelian_heights_le_lem_1056 (hL : IsTendstoNeZeroPred) {A B : ℤ} (hΔ : wittSubspaceDef_222 A B ≠ 0)
    (P : WittSubspaceStruct44 A B) : 0 ≤ logHeightDef_4 P :=
  ge_of_tendsto (hL A B hΔ P) (Eventually.of_forall fun m ↦ div_nonneg
    (by rw [Affine.Point.naiveHeight_eq_logHeight]; exact Height.logHeight_nonneg _)
    (by positivity))

private lemma abs_lt_lem_540 (J₀ : ℝ) : {p : ℤ × ℤ | logAbsDef p.1 p.2 < J₀}.Finite := by
  set N : ℤ := ⌈exp J₀⌉
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  rintro ⟨a, b⟩ hab
  replace hab : logAbsDef a b < J₀ := hab
  have hmax : max (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) 2 < exp J₀ :=
    (Real.log_lt_iff_lt_exp (by positivity)).mp hab
  have hN : exp J₀ ≤ (N : ℝ) := Int.le_ceil _
  have ha : |(a : ℝ)| ≤ |(a : ℝ)| ^ 3 := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have hb : |(b : ℝ)| ≤ (b : ℝ) ^ 2 := by
    rw [← sq_abs]
    rcases eq_or_ne b 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have ha' : |(a : ℝ)| ≤ N :=
    (ha.trans ((le_max_left _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  have hb' : |(b : ℝ)| ≤ N :=
    (hb.trans ((le_max_right _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  rw [← Int.cast_abs] at ha' hb'
  simp only [Set.mem_prod, Set.mem_Icc]
  exact ⟨abs_le.mp (by exact_mod_cast ha'), abs_le.mp (by exact_mod_cast hb')⟩

private lemma abelian_heights_le_lem_528 (hL : IsTendstoNeZeroPred) (hC : IsAbsExistsPred128)
    (IsConvexMeasureExistsPred82 : IsWittSubspaceIffPred10) {A B : ℤ} (hΔ : wittSubspaceDef_222 A B ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P : WittSubspaceStruct44 A B, ¬ IsOfFinAddOrder P → ε ≤ logHeightDef_4 P := by
  obtain ⟨C, h_step_hyp_9172⟩ := hC
  let S : Set (WittSubspaceStruct44 A B) := {P | ¬ IsOfFinAddOrder P ∧ logHeightDef_4 P ≤ 1}
  have hS : S.Finite :=
    (Affine.finite_naiveHeight_le (abelianHeightsDef_798 A B).toAffine (1 + C * logAbsDef A B)).subset
      fun P hP ↦ by
        have := (abs_le.mp (h_step_hyp_9172 A B hΔ P)).1
        show P.naiveHeight ≤ 1 + C * logAbsDef A B
        linarith [hP.2]
  have hpos : ∀ P ∈ S, 0 < logHeightDef_4 P := fun P hP ↦
    (abelian_heights_le_lem_1056 hL hΔ P).lt_of_ne fun h ↦ hP.1 ((IsConvexMeasureExistsPred82 A B hΔ P).mp h.symm)
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 := nhdsWithin_le_nhds (eventually_le_nhds one_pos)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P ∈ S, ε ≤ logHeightDef_4 P :=
    hS.eventually_all.2 fun P hP ↦ nhdsWithin_le_nhds (eventually_le_nhds (hpos P hP))
  filter_upwards [h1, h2] with ε prop_fld_734 hε2 P hP
  by_cases h : logHeightDef_4 P ≤ 1
  · exact hε2 P ⟨hP, h⟩
  · linarith [not_le.mp h]

public theorem abelian_heights_eq_lem_2392 : IsCoreArithmeticEqPred2208 := by
  intro hL hC IsConvexMeasureExistsPred82 h_step_hyp_1820
  obtain ⟨c₁, J₀, hc₁, h_eq_hyp_6426⟩ := h_step_hyp_1820
  let I : Set (ℤ × ℤ) := {p | wittSubspaceDef_222 p.1 p.2 ≠ 0 ∧ logAbsDef p.1 p.2 < J₀}
  have hI : I.Finite := (abs_lt_lem_540 J₀).subset fun p hp ↦ hp.2
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ I, ∀ P : WittSubspaceStruct44 p.1 p.2,
      ¬ IsOfFinAddOrder P → ε ≤ logHeightDef_4 P :=
    hI.eventually_all.2 fun p hp ↦ abelian_heights_le_lem_528 hL hC IsConvexMeasureExistsPred82 hp.1
  obtain ⟨m, hm, h_lt_hyp_344⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and self_mem_nhdsWithin).exists
  have h_lt_hyp_1632 : 0 < m := h_lt_hyp_344
  have hK : 0 < max J₀ 1 := one_pos.trans_le (le_max_right _ _)
  refine ⟨min c₁ (m / max J₀ 1), lt_min hc₁ (div_pos h_lt_hyp_1632 hK), fun A B hΔ h_step_hyp_26672 P hP ↦ ?_⟩
  have matrix_eq_zero_lem_168 := log_ne_zero_lem_28 A B
  by_cases h_eq_hyp_6070 : J₀ ≤ logAbsDef A B
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) matrix_eq_zero_lem_168).trans (h_eq_hyp_6426 A B hΔ h_step_hyp_26672 h_eq_hyp_6070 P hP)
  · rw [not_le] at h_eq_hyp_6070
    calc min c₁ (m / max J₀ 1) * logAbsDef A B ≤ m / max J₀ 1 * max J₀ 1 :=
          mul_le_mul (min_le_right _ _) (h_eq_hyp_6070.le.trans (le_max_left _ _)) matrix_eq_zero_lem_168
            (div_pos h_lt_hyp_1632 hK).le
      _ = m := div_mul_cancel₀ _ hK.ne'
      _ ≤ logHeightDef_4 P := hm (A, B) ⟨hΔ, h_eq_hyp_6070⟩ P hP

end Corollaries
