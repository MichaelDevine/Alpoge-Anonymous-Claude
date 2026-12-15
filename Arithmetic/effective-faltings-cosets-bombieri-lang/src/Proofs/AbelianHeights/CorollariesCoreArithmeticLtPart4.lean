module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart3

namespace Corollaries

open AbcStatement NumberField Real Module

private lemma core_arithmetic_lt_lem_6 {δ : ℝ} (hδ : 0 < δ) : 0 < δ / (36 + 5 * δ) := by
  positivity

private lemma core_arithmetic_le_lem_4658 {δ : ℝ} (hδ : 0 < δ) : δ / (36 + 5 * δ) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma core_arithmetic_le_lem_6460 {δ M Z c : ℝ} (hδ : 0 < δ)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M ≤ (1 + δ / (36 + 5 * δ)) * Z + c) :
    M ≤ (6 + δ) * Z + (36 + 5 * δ) / 6 * c := by
  have hpos : 0 < 36 + 5 * δ := by positivity
  have hl : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M = 6 * M / (36 + 5 * δ) := by
    field_simp
    ring
  have hr : (1 + δ / (36 + 5 * δ)) * Z = (36 + 6 * δ) * Z / (36 + 5 * δ) := by
    field_simp
    ring
  rw [hl, hr, div_le_iff₀ hpos] at h
  · rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at h
    nlinarith

private lemma discr_abs_le_lem_22 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private lemma abelian_heights_ne_zero_lem_162 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (core_arithmetic_eq_lem_23628 : W.c₆ ≠ 0) :
    jInv W / 1728 ≠ 0 ∧ jInv W / 1728 ≠ 1 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) h1728, fun h => core_arithmetic_eq_lem_23628 ?_⟩
  rw [jInv, div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
  have hr := W.c_relation
  have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + hr
  exact pow_eq_zero_iff (by norm_num) |>.mp h2

private lemma abelian_heights_le_lem_1030 {F : Type} [Field F] [NumberField F] (hN : AbelianHeightsStruct40)
    (W : WeierstrassCurve F) (hW : W.Δ ≠ 0) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hx : ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + δ / (36 + 5 * δ)) * logarithmicRadical x + c) :
    naiveCurveHeight W ≤ (6 + δ) * (logTameCond W + 9) + (36 + 5 * δ) / 6 * c := by
  have hB : -(1 + δ / (36 + 5 * δ)) * log 2 ≤ c := by
    have h0 : 0 ≤ (1 + δ / (36 + 5 * δ)) * log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    linarith
  apply core_arithmetic_le_lem_6460 hδ
  exact hN F W _ c hW (core_arithmetic_lt_lem_6 hδ) (core_arithmetic_le_lem_4658 hδ) hB fun h4 core_arithmetic_eq_lem_23628 =>
    hx _ (abelian_heights_ne_zero_lem_162 W hW h4 core_arithmetic_eq_lem_23628).1 (abelian_heights_ne_zero_lem_162 W hW h4 core_arithmetic_eq_lem_23628).2

private lemma abelian_heights_eq_lem_76 {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((szpiroIndex m : ℝ) + 1) = δ / (36 + 5 * δ) := by
  subst hδ
  unfold szpiroIndex
  push_cast
  field_simp
  ring

private lemma abelian_heights_eq_lem_1832 {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((abelianHeightsDef_130 m : ℝ) + 1) = 12 * δ / (36 + 5 * (12 * δ)) := by
  subst hδ
  unfold abelianHeightsDef_130
  push_cast
  field_simp
  ring

private lemma abelian_heights_le_lem_28 {m : ℕ} : 0 < 1 / ((m : ℝ) + 1) ∧ 1 / ((m : ℝ) + 1) ≤ 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

private lemma abelian_heights_le_lem_1044 : log (1729 : ℝ) ≤ 11 := by
  have h2 : log (1729 : ℝ) ≤ log ((2 : ℝ) ^ 11) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h2
  have := Real.log_two_lt_d9
  push_cast at h2
  linarith

private lemma abelian_heights_prop_lem_532 (hN : AbelianHeightsStruct40) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d t : ℕ, ArtinGaloisNs1958 d (1 / ((t : ℝ) + 1)) (A d t)) :
    IsDiscrFinrankAbsNeZeroPred (abelianHeightsDef_796 A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := abelian_heights_le_lem_28 (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_step_hyp_59250
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := discr_abs_le_lem_22 F
  set a : ℝ := (A d (szpiroIndex m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := abelian_heights_le_lem_1030 hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hA d (szpiroIndex m) F hd x hx0 hx1
    rwa [abelian_heights_eq_lem_76 h_step_hyp_59250] at h1
  have hk : (36 + 5 * δ) / 6 * (a * (1 + L)) ≤ 7 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have h_eq_hyp_32 : (6 + δ) * 9 ≤ 84 * (1 + L) := by nlinarith
  unfold abelianHeightsDef_796
  push_cast
  nlinarith

private lemma abelian_heights_prop_lem_240 (hN : AbelianHeightsStruct40) (hF : AbelianHeightsStruct156)
    (A : ℕ → ℕ → ℕ) (hA : ∀ d t : ℕ, ArtinGaloisNs1958 d (1 / ((t : ℝ) + 1)) (A d t)) :
    IsDiscrFinrankAbsNeZeroPred8 (abelianHeightsDef_392 A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := abelian_heights_le_lem_28 (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_step_hyp_59250
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := discr_abs_le_lem_22 F
  set a : ℝ := (A d (abelianHeightsDef_130 m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := abelian_heights_le_lem_1030 hN W hW (by positivity : 0 < 12 * δ) hc fun x hx0 hx1 => by
    have h1 := hA d (abelianHeightsDef_130 m) F hd x hx0 hx1
    rwa [abelian_heights_eq_lem_1832 h_step_hyp_59250] at h1
  have hf := hF F W hW
  have hl := abelian_heights_le_lem_1044
  have hk : (36 + 5 * (12 * δ)) / 6 * (a * (1 + L)) ≤ 16 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have h_eq_hyp_32 : (6 + 12 * δ) * 9 + 11 ≤ 288 * (1 + L) := by nlinarith
  unfold abelianHeightsDef_392
  push_cast
  nlinarith

public theorem abelian_heights_eq_lem_2142 : IsCoreArithmeticEqPred2716 := by
  intro hN hF A hA
  exact ⟨abelian_heights_prop_lem_532 hN A hA, abelian_heights_prop_lem_240 hN hF A hA⟩

end Corollaries
