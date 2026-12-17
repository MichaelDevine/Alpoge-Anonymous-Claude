module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

namespace AuxNs3019

open aux_sym_4157 NumberField Real Module

private lemma aux_lt_lem_23 {δ : ℝ} (hδ : 0 < δ) : 0 < δ / (36 + 5 * δ) := by
  positivity

private lemma aux_lem_22634 {δ : ℝ} (hδ : 0 < δ) : δ / (36 + 5 * δ) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma aux_le_lem_10144 {δ M Z c : ℝ} (hδ : 0 < δ)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M ≤ (1 + δ / (36 + 5 * δ)) * Z + c) :
    M ≤ (6 + δ) * Z + (36 + 5 * δ) / 6 * c := by
  have hpos : 0 < 36 + 5 * δ := by positivity
  have hl : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M = 6 * M / (36 + 5 * δ) := by
    field_simp
    ring
  have hr : (1 + δ / (36 + 5 * δ)) * Z = (36 + 6 * δ) * Z / (36 + 5 * δ) := by
    field_simp
    ring
  rw [hl, hr, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne'] at h
  nlinarith

private lemma aux_eq_lem_8002 {δ : ℝ} (hδ : 0 < δ) :
    (36 + 5 * δ) / 6 * (1 + δ / (36 + 5 * δ)) = 6 + δ := by
  have hpos : 0 < 36 + 5 * δ := by positivity
  field_simp
  ring

private lemma log_le_lem_384 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private lemma ne_zero_of_weierstrass_lem_12 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (aux_sym_10106 : W.c₆ ≠ 0) :
    aux_sym_4971 W / 1728 ≠ 0 ∧ aux_sym_4971 W / 1728 ≠ 1 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) h1728, fun h => aux_sym_10106 ?_⟩
  rw [aux_sym_4971, div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
  have hr := W.c_relation
  have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + hr
  exact pow_eq_zero_iff (by norm_num) |>.mp h2

private lemma le_of_weierstrass_number_field_lem_5 {F : Type} [Field F] [NumberField F] (hN : weierstrassNumberFieldLogDef_2)
    (W : WeierstrassCurve F) (hW : W.Δ ≠ 0) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hx : ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + δ / (36 + 5 * δ)) * finrankIdealLogDef_6 x + c) :
    naiveCurveHeightInternal W ≤ (6 + δ) * (logTameCond_2 W + 9) + (36 + 5 * δ) / 6 * c := by
  have hB : -(1 + δ / (36 + 5 * δ)) * log 2 ≤ c := by
    have h0 : 0 ≤ (1 + δ / (36 + 5 * δ)) * log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    linarith
  apply aux_le_lem_10144 hδ
  exact hN F W _ c hW (aux_lt_lem_23 hδ) (aux_lem_22634 hδ) hB fun h4 aux_sym_10106 =>
    hx _ (ne_zero_of_weierstrass_lem_12 W hW h4 aux_sym_10106).1 (ne_zero_of_weierstrass_lem_12 W hW h4 aux_sym_10106).2

private lemma aux_lem_11519 (hN : weierstrassNumberFieldLogDef_2) (hU : auxDef_122) : weierstrassNumberFieldFinrankDef_52 := by
  intro δ hδ d
  obtain ⟨A, hA⟩ := hU _ (aux_lt_lem_23 hδ) d
  refine ⟨9 * (6 + δ) + (36 + 5 * δ) / 6 * max A 0, fun F _ _ hd W hW => ?_⟩
  have hD := log_le_lem_384 F
  have hm : A ≤ max A 0 := le_max_left A 0
  have hm0 : 0 ≤ max A 0 := le_max_right A 0
  have hc : 0 ≤ max A 0 * (1 + log |(discr F : ℝ)|) := mul_nonneg hm0 (by linarith)
  have h := le_of_weierstrass_number_field_lem_5 hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hA F hd x hx0 hx1
    have h2 : A * (1 + log |(discr F : ℝ)|) ≤ max A 0 * (1 + log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right hm (by linarith)
    linarith
  have h_step_256 : 9 * (6 + δ) ≤ 9 * (6 + δ) * (1 + log |(discr F : ℝ)|) := by nlinarith
  linarith

private lemma aux_lem_10080 (hN : weierstrassNumberFieldLogDef_2) (hU : auxDef_2601) :
    weierstrassNumberFieldFinrankDef_48 := by
  intro δ hδ d
  obtain ⟨C, hC⟩ := hU _ (aux_lt_lem_23 hδ) d
  refine ⟨9 * (6 + δ) + (36 + 5 * δ) / 6 * max C 0, fun F _ _ hd W hW => ?_⟩
  have hD : 0 ≤ log |(discr F : ℝ)| / d :=
    div_nonneg (log_le_lem_384 F) (Nat.cast_nonneg d)
  have hm : C ≤ max C 0 := le_max_left C 0
  have hm0 : 0 ≤ max C 0 := le_max_right C 0
  have he : 0 < 1 + δ / (36 + 5 * δ) := by positivity
  have hc : 0 ≤ (1 + δ / (36 + 5 * δ)) * (log |(discr F : ℝ)| / d) + max C 0 := by positivity
  have h := le_of_weierstrass_number_field_lem_5 hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hC F hd x hx0 hx1
    rw [mul_add] at h1
    linarith
  have hk : (36 + 5 * δ) / 6 * ((1 + δ / (36 + 5 * δ)) * (log |(discr F : ℝ)| / d) + max C 0) =
      (6 + δ) * (log |(discr F : ℝ)| / d) + (36 + 5 * δ) / 6 * max C 0 := by
    rw [mul_add, ← mul_assoc, aux_eq_lem_8002 hδ]
  rw [hk] at h
  linarith

private lemma aux_lem_12152 (hF : weierstrassNumberFieldLogDef_4) (hS : weierstrassNumberFieldFinrankDef_52) :
    weierstrassNumberFieldFinrankDef_33 := by
  intro δ hδ d
  obtain ⟨A, hA⟩ := hS (12 * δ) (by positivity) d
  refine ⟨(max A 0 + log 1729) / 12, fun F _ _ hd W hW => ?_⟩
  have hD := log_le_lem_384 F
  have h1 := hF F W hW
  have h2 := hA F hd W hW
  have hl : 0 ≤ log (1729 : ℝ) := Real.log_nonneg (by norm_num)
  have h3 : A * (1 + log |(discr F : ℝ)|) ≤ max A 0 * (1 + log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_max_left A 0) (by linarith)
  have h4 : log 1729 ≤ log 1729 * (1 + log |(discr F : ℝ)|) := by nlinarith
  linarith

private lemma aux_lem_21880 (hF : weierstrassNumberFieldLogDef_4) (hS : weierstrassNumberFieldFinrankDef_48) :
    weierstrassNumberFieldFinrankDef_10 := by
  intro δ hδ d
  obtain ⟨C, hC⟩ := hS (12 * δ) (by positivity) d
  refine ⟨(C + log 1729) / 12, fun F _ _ hd W hW => ?_⟩
  have h1 := hF F W hW
  have h2 := hC F hd W hW
  linarith

public theorem aux_lem_18567 : auxDef_8785 := by
  intro hN hF
  refine ⟨fun hU => ?_, fun hU => ?_⟩
  · have hS := aux_lem_11519 hN hU
    exact ⟨hS, aux_lem_12152 hF hS⟩
  · have hS := aux_lem_10080 hN hU
    exact ⟨hS, aux_lem_21880 hF hS⟩

end AuxNs3019
