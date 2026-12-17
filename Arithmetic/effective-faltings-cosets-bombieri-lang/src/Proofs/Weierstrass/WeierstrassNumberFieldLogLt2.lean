module
public import Proofs.NumberField.NumberFieldComputableCard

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
  rw [hl, hr, div_le_iff₀ hpos] at h
  · rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at h
    nlinarith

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

private lemma aux_lem_997 {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((szpiroIndex_2 m : ℝ) + 1) = δ / (36 + 5 * δ) := by
  subst hδ
  unfold szpiroIndex_2
  push_cast
  field_simp
  ring

private lemma aux_lem_18940 {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((aux_sym_1522 m : ℝ) + 1) = 12 * δ / (36 + 5 * (12 * δ)) := by
  subst hδ
  unfold aux_sym_1522
  push_cast
  field_simp
  ring

private lemma aux_le_lem_207 {m : ℕ} : 0 < 1 / ((m : ℝ) + 1) ∧ 1 / ((m : ℝ) + 1) ≤ 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

private lemma log_le_lem_773 : log (1729 : ℝ) ≤ 11 := by
  have h2 : log (1729 : ℝ) ≤ log ((2 : ℝ) ^ 11) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h2
  have := Real.log_two_lt_d9
  push_cast at h2
  linarith

private lemma aux_lem_24113 (hN : weierstrassNumberFieldLogDef_2) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d t : ℕ, aux_sym_6738 d (1 / ((t : ℝ) + 1)) (A d t)) :
    weierstrassNumberFieldFinrankDef_21 (auxDef_13226 A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := aux_le_lem_207 (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_step_52427
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := log_le_lem_384 F
  set a : ℝ := (A d (szpiroIndex_2 m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := le_of_weierstrass_number_field_lem_5 hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hA d (szpiroIndex_2 m) F hd x hx0 hx1
    rwa [aux_lem_997 h_step_52427] at h1
  have hk : (36 + 5 * δ) / 6 * (a * (1 + L)) ≤ 7 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have h_step_256 : (6 + δ) * 9 ≤ 84 * (1 + L) := by nlinarith
  unfold auxDef_13226
  push_cast
  nlinarith

private lemma aux_lem_10670 (hN : weierstrassNumberFieldLogDef_2) (hF : weierstrassNumberFieldLogDef_4)
    (A : ℕ → ℕ → ℕ) (hA : ∀ d t : ℕ, aux_sym_6738 d (1 / ((t : ℝ) + 1)) (A d t)) :
    weierstrassNumberFieldFinrankDef_75 (auxDef_5952 A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := aux_le_lem_207 (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_step_52427
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := log_le_lem_384 F
  set a : ℝ := (A d (aux_sym_1522 m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := le_of_weierstrass_number_field_lem_5 hN W hW (by positivity : 0 < 12 * δ) hc fun x hx0 hx1 => by
    have h1 := hA d (aux_sym_1522 m) F hd x hx0 hx1
    rwa [aux_lem_18940 h_step_52427] at h1
  have hf := hF F W hW
  have hl := log_le_lem_773
  have hk : (36 + 5 * (12 * δ)) / 6 * (a * (1 + L)) ≤ 16 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have h_step_256 : (6 + 12 * δ) * 9 + 11 ≤ 288 * (1 + L) := by nlinarith
  unfold auxDef_5952
  push_cast
  nlinarith

public theorem aux_lem_22234 : auxDef_12589 := by
  intro hN hF A hA
  exact ⟨aux_lem_24113 hN A hA, aux_lem_10670 hN hF A hA⟩

end AuxNs3019
