import Proofs.MvPolynomial.MvpolyPrimeLog8
import Proofs.MvPolynomial.MvpolyPolyAevalLe2

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191 MvPolynomial

theorem log_le_lem_169 {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    Real.log ((d : ℝ) * L * (L + 1) ^ d) ≤ 2 * d * (1 + Real.log L) := by
  have h_step_21006 : (0 : ℝ) < d := by exact_mod_cast hd
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_25146 : 0 < L := by linarith
  have h_step_8789 : 0 < L + 1 := by linarith
  have h_step_19180 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h_step_40286 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos h_step_21006
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have h_step_33487 : Real.log (L + 1) ≤ 1 + Real.log L := by
    have h2 : L + 1 ≤ 2 * L := by linarith
    have := Real.log_le_log h_step_8789 h2
    rw [Real.log_mul two_ne_zero h_step_25146.ne'] at this
    linarith
  rw [Real.log_mul (mul_pos h_step_21006 h_step_25146).ne' (pow_ne_zero _ h_step_8789.ne'),
    Real.log_mul h_step_21006.ne' h_step_25146.ne', Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left h_step_33487 h_step_21006.le, mul_le_mul_of_nonneg_right aux_sym_1538 h_step_19180]

theorem aux_le_lem_631 (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ x' y' : ℤ, 0 < y' ∧ y' ≤ y ∧ IsCoprime x' y' ∧ (x : ℝ) / y = x' / y' := by
  obtain ⟨g, x', y', hg0, aux_sym_8282, hx, hy'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right x
      hy.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have h_step_44101 : 0 < y' := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨x', y', h_step_44101, ?_, Int.isCoprime_iff_gcd_eq_one.mpr aux_sym_8282, ?_⟩
  · nlinarith
  · have h_step_52882 : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hyR : (y' : ℝ) ≠ 0 := by     exact_mod_cast h_step_44101.ne'
    rw [hx, hy']
    push_cast
    field_simp

theorem le_of_log_lem_43 {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e ≤ Real.log B) :
    y ^ e ≤ B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_le_exp.mpr h

theorem lt_of_log_lem_4 {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem of_poly_log_lem_2 {d t : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (h_step_23599 : 3 ≤ d → ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → IsCoprime x y → |α - x / y| ≤ 1 →
        C * (1 + Real.log (AuxNs382 f)) ≤ Real.log y →
        (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d) < |α - x /
            y|) :
    polyLogAevalDef_2 d (1 / ((t : ℝ) + 1)) (((d : ℝ) + 4) * (C + 8 * ((d : ℝ) + 2) * ((t : ℝ) + 1))) := by
  intro f hfd hirr α hα x y hy aux_sym_5417
  have aux_sym_5173 : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hF0 : aux_sym_2598 (AuxNs6682.mvpolyPolyCoeffDef_28 d f) x y ≠ 0 :=
      AuxNs6682.ne_zero_of_poly_lem_4 hfd hd hirr x y hy.ne'
  have aux_sym_9303 : 1 ≤ AuxNs382 f := by
    rw [← AuxNs6682.eq_of_poly_lem_282 d f]
    apply AuxNs6682.le_of_mvpoly_lem_173
    intro h
    apply hF0
    rw [h]
    simp [aux_sym_2598]
  have h_step_19180 : 0 ≤ Real.log (AuxNs382 f) := Real.log_nonneg aux_sym_9303
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set AuxStruct291 := 1 + Real.log (AuxNs382 f) with h_step_20551
  have h_step_25142 : 1 ≤ AuxStruct291 := by linarith
  set T : ℝ := (t : ℝ) + 1 with hT
  have aux_sym_9572 : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  set e : ℝ := 1 / T with he
  have he0 : 0 < e := by positivity
  have h_step_14050 : e * T = 1 := by
    rw [he]
    field_simp
  have aux_sym_7773 : 0 ≤ C * AuxStruct291 := mul_nonneg hC (by linarith)
  have h_step_34892 : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * AuxStruct291 ≤ Real.log y := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 4) aux_sym_7773]
  have h_step_38403 : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * AuxStruct291 ≤ e * Real.log y := by
    have := mul_le_mul_of_nonneg_left h_step_34892 he0.le
    calc 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * AuxStruct291
        = e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * AuxStruct291) := by
          rw [show e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * AuxStruct291) =
            8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * AuxStruct291 * (e * T) by ring, h_step_14050, mul_one]
      _ ≤ e * Real.log y := this
  have h_step_16264 : 0 ≤ Real.log y := Real.log_nonneg hy1
  by_cases h1 : 1 < |α - x / y|
  · exact lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)) h1
  push_neg at h1
  have h_step_30515 : 0 < (d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d := by
    have : (0 : ℝ) < AuxNs382 f + 1 := by linarith
    have : (0 : ℝ) < AuxNs382 f := by linarith
    have : (0 : ℝ) < d := by linarith
    positivity
  have h_step_51460 : Real.log ((d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d) ≤ 2 * d * AuxStruct291 :=
    log_le_lem_169 (by omega) aux_sym_9303
  obtain ⟨x', y', h_step_44101, h_step_48050, aux_sym_8282, heq⟩ := aux_le_lem_631 x hy
  have h_step_7821 : (0 : ℝ) < y' := by exact_mod_cast h_step_44101
  have h_step_15002 : (1 : ℝ) ≤ y' := by exact_mod_cast h_step_44101
  have h_step_53206 : Real.log y' ≤ Real.log y := Real.log_le_log h_step_7821 (by exact_mod_cast h_step_48050)
  have h_step_5369 : 0 ≤ Real.log y' := Real.log_nonneg h_step_15002
  rw [heq] at h1 ⊢
  by_cases h_step_49023 : 3 ≤ d ∧ C * AuxStruct291 ≤ Real.log y'
  · have hR := h_step_23599 h_step_49023.1 f hfd hirr α hα x' y' h_step_44101 aux_sym_8282 h1 h_step_49023.2
    refine lt_of_le_of_lt ?_ hR
    have h_step_35682 : 0 < (y' : ℝ) ^ (-(2 + 11 / (12 * T))) / ((d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d) := by
      positivity
    apply le_of_log_lem_43 aux_sym_5173 h_step_35682
    rw [Real.log_div (Real.rpow_pos_of_pos h_step_7821 _).ne' h_step_30515.ne', Real.log_rpow h_step_7821]
    have h_step_11541 : 11 / (12 * T) = 11 / 12 * e := by
      rw [he]
      field_simp
    rw [h_step_11541]
    have hK' : Real.log ((d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d) ≤ e * Real.log y / 12 := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 + 3 * d + 8) (by linarith : (0 :
          ℝ) ≤ AuxStruct291)]
    linarith [mul_le_mul_of_nonneg_left h_step_53206 (by positivity : (0 : ℝ) ≤ 2 + 11 / 12 * e)]
  · have hL := le_of_poly_aeval_lem_2 hfd hd hirr hα h_step_44101 h1
    refine lt_of_lt_of_le ?_ hL
    have h_step_35682 : 0 < 1 / ((d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d * (y' : ℝ) ^ d) := by positivity
    apply lt_of_log_lem_4 aux_sym_5173 h_step_35682
    rw [one_div, Real.log_inv, Real.log_mul h_step_30515.ne' (pow_pos h_step_7821 d).ne', Real.log_pow]
    by_cases h_step_56180 : 3 ≤ d
    · have hlt : Real.log y' < C * AuxStruct291 := by
        by_contra hc
        exact h_step_49023 ⟨h_step_56180, not_lt.mp hc⟩
      have aux_sym_6653 : (0 : ℝ) < d := by linarith
      have hA : (d : ℝ) * Real.log y' < d * (C * AuxStruct291) := mul_lt_mul_of_pos_left hlt aux_sym_6653
      have hB : (d : ℝ) * (C * AuxStruct291) + 2 * d * AuxStruct291 ≤ 2 * Real.log y := by
        have hP : 0 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T - 2 * d := by
          have h_step_17156 : 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * 1 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T
              :=
            mul_le_mul_of_nonneg_left aux_sym_9572 (by positivity)
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 14) (sq_nonneg (d : ℝ))]
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 8) aux_sym_7773,
          mul_nonneg hP (by linarith : (0 : ℝ) ≤ AuxStruct291)]
      have h_step_34831 : 0 ≤ e * Real.log y := mul_nonneg he0.le h_step_16264
      linarith
    · have aux_sym_5488 : d = 2 := by omega
      subst aux_sym_5488
      have hA : (((2 : ℕ) : ℝ))   * Real.log y' ≤ 2 * Real.log y := by
        push_cast
        linarith
      push_cast at h_step_38403 h_step_51460 hA ⊢
      linarith

theorem lt_of_poly_log_lem {adm : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hC : mvpolyDef_46 adm C)
    {d t : ℕ} (hK : adm (logDef_85 d t) d (2 + 5 / (6 * ((t : ℝ) + 1))))
    (hd : 3 ≤ d) {f : Polynomial ℤ} (hfd : f.natDegree = d) (hirr : Irreducible (f.map
        (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) (h1 : |α -
        x / y| ≤ 1)
    (hY : (C (logDef_85 d t) d (auxDef_2416 t) : ℝ) * (1 + Real.log (AuxNs382 f)) ≤ Real.log y) :
    (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d) < |α - x / y|
        := by
  have aux_sym_5173 : (0 : ℝ) < y := by exact_mod_cast hy
  have aux_sym_799 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have h_step_56180 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_9423 : 1 / (((auxDef_2416 t : ℕ) : ℝ) + 1) = 1 / (12 * ((t : ℝ) + 1)) := by
    rw [show ((auxDef_2416 t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold auxDef_2416; push_cast; ring]
  have h_step_14779 : 1 / (12 * ((t : ℝ) + 1)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_step_36104 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have aux_sym_8713 : 1 / (((auxDef_2416 t : ℕ) : ℝ) + 1) ≤ (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) := by
    rw [h_step_9423]
    linarith
  have hsum : (2 + 5 / (6 * ((t : ℝ) + 1))) + 1 / (((auxDef_2416 t : ℕ) : ℝ) + 1) =
      2 + 11 / (12 * ((t : ℝ) + 1)) := by
    rw [h_step_9423]
    field_simp
    ring
  have hn : 2 ≤ logDef_85 d t := by
    unfold logDef_85
    omega
  have hF0 : aux_sym_2598 (AuxNs6682.mvpolyPolyCoeffDef_28 d f) x y ≠ 0 :=
      AuxNs6682.ne_zero_of_poly_lem_4 hfd (by omega) hirr x y
      hy.ne'
  have aux_sym_9303 : 1 ≤ AuxNs382 f := by
    rw [← AuxNs6682.eq_of_poly_lem_282 d f]
    apply AuxNs6682.le_of_mvpoly_lem_173
    intro h
    apply hF0
    rw [h]
    simp [aux_sym_2598]
  have hM : (y : ℝ) ≤ auxDef_10087 x y := by
    unfold auxDef_10087
    rw [abs_of_pos aux_sym_5173]
    exact le_max_right _ _
  have hMp : 0 < auxDef_10087 x y := lt_of_lt_of_le aux_sym_5173 hM
  have h_step_28198 : (C (logDef_85 d t) d (auxDef_2416 t) : ℝ) * (1 + Real.log (aux_sym_9593 (AuxNs6682.mvpolyPolyCoeffDef_28
      d f))) ≤
      Real.log (auxDef_10087 x y) := by
    rw [AuxNs6682.eq_of_poly_lem_282]
    exact hY.trans (Real.log_le_log aux_sym_5173 hM)
  have aux_sym_8976 := hC (logDef_85 d t) d (auxDef_2416 t) hn hd _ hK aux_sym_8713 (AuxNs6682.mvpolyPolyCoeffDef_28 d f)
    ⟨AuxNs6682.of_poly_lem_233 hfd.le,
        AuxNs6682.mvpoly_of_poly_lem_2 hfd hirr⟩ x y hxy hF0 h_step_28198
  set E : ℝ := (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 1 / (((auxDef_2416 t : ℕ) : ℝ) + 1) with h_step_41183
  have h_step_4308 : 0 ≤ E := by
    rw [h_step_41183]
    linarith
  have h_step_34296 : (0 : ℝ) < |((aux_sym_2598 (AuxNs6682.mvpolyPolyCoeffDef_28 d f) x y : ℤ) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hF0
  have aux_sym_3307 : auxDef_10087 x y ^ E < |((aux_sym_2598 (AuxNs6682.mvpolyPolyCoeffDef_28 d f) x y : ℤ) : ℝ)| := by
    rw [Real.rpow_def_of_pos hMp, ← Real.exp_log h_step_34296]
    apply Real.exp_lt_exp.mpr
    linarith [aux_sym_8976]
  have aux_sym_8175 : (y : ℝ) ^ E < |((aux_sym_2598 (AuxNs6682.mvpolyPolyCoeffDef_28 d f) x y : ℤ) : ℝ)| :=
    lt_of_le_of_lt (Real.rpow_le_rpow aux_sym_5173.le hM h_step_4308) aux_sym_3307
  have aux_sym_10764 := le_of_poly_aeval_lem_4 hfd (by omega) hirr hα hy h1
  have hsplit : (y : ℝ) ^ E = (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add aux_sym_5173, ← hsum, h_step_41183]
    congr 1
    ring
  have h_step_21006 : (0 : ℝ) < d := by linarith
  have h_step_30515 : 0 < (d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d := by
    have : (0 : ℝ) < AuxNs382 f + 1 := by linarith
    have : (0 : ℝ) < AuxNs382 f := by linarith
    positivity
  rw [div_lt_iff₀ h_step_30515]
  have h_step_7688 : (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) <
      (y : ℝ) ^ d * (d * AuxNs382 f * (AuxNs382 f + 1) ^ d * |α - x / y|) := by
    rw [← hsplit]
    exact lt_of_lt_of_le aux_sym_8175 aux_sym_10764
  have := lt_of_mul_lt_mul_left h_step_7688 (pow_nonneg aux_sym_5173.le d)
  linarith


theorem aux_lem_1109 {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : auxDef_6390 (logDef_85 d t) d (2 + 5 / (6 * ((t : ℝ) +
    1))) := by
  unfold auxDef_6390
  have aux_sym_9572 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have aux_sym_4786 : (t : ℝ) + 1 ≠ 0 := by linarith
  have aux_sym_6035 : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have h_step_4734 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at aux_sym_6035 h_step_4734 ⊢
  have h_step_18868 : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have aux_sym_2439 : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have h_step_54988 : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have h_step_24191 : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [h_step_24191, le_div_iff₀ (by positivity)]
    nlinarith
  have aux_sym_4200 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have aux_sym_5187 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h_step_53201 : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have aux_sym_6094 : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) :=
          pow_le_pow_left₀ aux_sym_2439 aux_sym_4200 _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [h_step_53201]; linarith)
      _ ≤ 1 / 2 := aux_sym_5187
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : logDef_85 d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold logDef_85
    ring
  have hpn : (1 - x) ^ logDef_85 d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ logDef_85 d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one aux_sym_2439 (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg aux_sym_2439 _) aux_sym_6094 _
  have aux_sym_1538 : (d : ℝ) * (1 - x) ^ logDef_85 d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ logDef_85 d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ logDef_85 d t * (1 - x) ^ logDef_85 d t)
      = ((2 + δ) ^ 2) ^ logDef_85 d t * ((d : ℝ) * (1 - x) ^ logDef_85 d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ logDef_85 d t * 1 := mul_le_mul_of_nonneg_left aux_sym_1538 (by positivity)
    _ = ((2 + δ) ^ 2) ^ logDef_85 d t := mul_one _

theorem aux_lem_24744 : auxDef_11940 := by
  intro C hC d t hd
  have h := of_poly_log_lem_2 (t := t) hd (C := (C (logDef_85 d t) d (auxDef_2416 t) : ℝ)) (Nat.cast_nonneg
      _)
    (fun h_step_56180 _ hfd hirr _ hα _ _ hy hxy h1 hY =>
      lt_of_poly_log_lem (adm := auxDef_6390) hC (aux_lem_1109 (by omega) t) h_step_56180 hfd hirr hα hy hxy h1 hY)
  unfold auxDef_3812
  push_cast
  exact h

end aux_sym_4781.AuxNs6450
