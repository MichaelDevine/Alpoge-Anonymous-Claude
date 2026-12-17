module
public import Proofs.General.AuxLemmas1298
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Northcott

namespace AuxNs3019

open Real Filter Topology WeierstrassCurve

private lemma aux_le_lem_8591 (A B : ℤ) : 0 ≤ logDef_64 A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma aux_le_lem_9498 (hL : tendstoNhdsFilterDef_2) {A B : ℤ} (hΔ : aux_sym_2112 A B ≠ 0)
    (P : auxDef_2138 A B) : 0 ≤ filterDef_7 P :=
  ge_of_tendsto (hL A B hΔ P) (Eventually.of_forall fun m ↦ div_nonneg
    (by rw [Affine.Point.naiveHeight_eq_logHeight]; exact Height.logHeight_nonneg _)
    (by positivity))

private lemma aux_lt_lem_1312 (J₀ : ℝ) : {p : ℤ × ℤ | logDef_64 p.1 p.2 < J₀}.Finite := by
  set N : ℤ := ⌈exp J₀⌉
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  rintro ⟨a, b⟩ hab
  replace hab : logDef_64 a b < J₀ := hab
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

private lemma aux_sym_4993 (hL : tendstoNhdsFilterDef_2) (hC : auxDef_4690)
    (aux_sym_5944 : auxDef_12938) {A B : ℤ} (hΔ : aux_sym_2112 A B ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P : auxDef_2138 A B, ¬ IsOfFinAddOrder P → ε ≤ filterDef_7 P := by
  obtain ⟨C, h_step_8071⟩ := hC
  let S : Set (auxDef_2138 A B) := {P | ¬ IsOfFinAddOrder P ∧ filterDef_7 P ≤ 1}
  have hS : S.Finite :=
    (Affine.finite_naiveHeight_le (weierstrassDef_71 A B).toAffine (1 + C * logDef_64 A B)).subset
      fun P hP ↦ by
        have := (abs_le.mp (h_step_8071 A B hΔ P)).1
        show P.naiveHeight ≤ 1 + C * logDef_64 A B
        linarith [hP.2]
  have hpos : ∀ P ∈ S, 0 < filterDef_7 P := fun P hP ↦
    (aux_le_lem_9498 hL hΔ P).lt_of_ne fun h ↦ hP.1 ((aux_sym_5944 A B hΔ P).mp h.symm)
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 := nhdsWithin_le_nhds (eventually_le_nhds one_pos)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P ∈ S, ε ≤ filterDef_7 P :=
    hS.eventually_all.2 fun P hP ↦ nhdsWithin_le_nhds (eventually_le_nhds (hpos P hP))
  filter_upwards [h1, h2] with ε aux_sym_3785 hε2 P hP
  by_cases h : filterDef_7 P ≤ 1
  · exact hε2 P ⟨hP, h⟩
  · linarith [not_le.mp h]

public theorem aux_lem_24634 : auxDef_10457 := by
  intro hL hC aux_sym_5944 h_step_1583
  obtain ⟨c₁, J₀, hc₁, h_step_37040⟩ := h_step_1583
  let I : Set (ℤ × ℤ) := {p | aux_sym_2112 p.1 p.2 ≠ 0 ∧ logDef_64 p.1 p.2 < J₀}
  have hI : I.Finite := (aux_lt_lem_1312 J₀).subset fun p hp ↦ hp.2
  have aux_sym_398 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ I, ∀ P : auxDef_2138 p.1 p.2,
      ¬ IsOfFinAddOrder P → ε ≤ filterDef_7 P :=
    hI.eventually_all.2 fun p hp ↦ aux_sym_4993 hL hC aux_sym_5944 hp.1
  obtain ⟨m, hm, h_step_8699⟩ := (aux_sym_398.and self_mem_nhdsWithin).exists
  have h_step_39569 : 0 < m := h_step_8699
  have hK : 0 < max J₀ 1 := one_pos.trans_le (le_max_right _ _)
  refine ⟨min c₁ (m / max J₀ 1), lt_min hc₁ (div_pos h_step_39569 hK), fun A B hΔ h_step_23599 P hP ↦ ?_⟩
  have aux_sym_5952 := aux_le_lem_8591 A B
  by_cases h_step_34892 : J₀ ≤ logDef_64 A B
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) aux_sym_5952).trans (h_step_37040 A B hΔ h_step_23599 h_step_34892 P hP)
  · rw [not_le] at h_step_34892
    calc min c₁ (m / max J₀ 1) * logDef_64 A B ≤ m / max J₀ 1 * max J₀ 1 :=
          mul_le_mul (min_le_right _ _) (h_step_34892.le.trans (le_max_left _ _)) aux_sym_5952
            (div_pos h_step_39569 hK).le
      _ = m := div_mul_cancel₀ _ hK.ne'
      _ ≤ filterDef_7 P := hm (A, B) ⟨hΔ, h_step_34892⟩ P hP

end AuxNs3019
