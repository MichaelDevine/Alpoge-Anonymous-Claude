import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldValuation
import Proofs.Weierstrass.WeierstrassPolyEvalEq
import Proofs.Weierstrass.WeierstrassPolyCoeff

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_8266.C.AuxNs4196

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem complex_norm_eq_lem_41 (j : ℕ) : ‖((j : ℂ)) ^ 2‖ = (j : ℝ) ^ 2 := by
  rw [norm_pow, Complex.norm_natCast]

theorem norm_le_of_complex_lem_13 (e w r : ℂ) (t R : ℝ) (hR : 2 ≤ R) (ht : 0 ≤ t) (hr : ‖r‖ ≤ R)
    (he : ‖e‖ ≤ t ^ 2) (hw : ‖w‖ ≤ 2 * t) (h_step_41314 : 15 * (t * R) ≤ 2) :
    ‖aux_sym_3201 e w r - 2 * (1 + r)‖ ≤ 15 * R * t := by
  have h_step_12408 : 0 ≤ R := by linarith
  have h_step_26088 : 0 ≤ t * R := mul_nonneg ht h_step_12408
  have hq : ‖e * r‖ ≤ t ^ 2 * R := by
    rw [norm_mul]; exact mul_le_mul he hr (norm_nonneg _) (by positivity)
  have aux_sym_799 : t ≤ 1 / 15 := by nlinarith
  have aux_sym_5010 : t ^ 2 * R ≤ 2 / 225 := by nlinarith
  have hq' : ‖e * r‖ ≤ 2 / 225 := hq.trans aux_sym_5010
  have h_step_45880 : (9 / 10 : ℝ) ≤ ‖1 - e * r‖ := by
    have := norm_sub_norm_le (1 : ℂ) (e * r)
    rw [norm_one] at this; linarith
  have aux_sym_8036 : 1 - e * r ≠ 0 := by
    intro h; rw [h, norm_zero] at h_step_45880; norm_num at h_step_45880
  have eq : aux_sym_3201 e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold aux_sym_3201; field_simp; ring
  have h_step_55426 : ‖3 * (e * r) - (e * r) ^ 2‖ ≤ 4 * (t ^ 2 * R) := by
    calc ‖3 * (e * r) - (e * r) ^ 2‖ ≤ ‖3 * (e * r)‖ + ‖(e * r) ^ 2‖ := norm_sub_le _ _
      _ = 3 * ‖e * r‖ + ‖e * r‖ ^ 2 := by rw [norm_mul, norm_pow]; norm_num
      _ ≤ 4 * (t ^ 2 * R) := by nlinarith [norm_nonneg (e * r)]
  have h1r : ‖1 + r‖ ≤ 1 + R := by
    calc ‖1 + r‖ ≤ ‖(1 : ℂ)‖ + ‖r‖ := norm_add_le _ _
      _ ≤ 1 + R := by rw [norm_one]; linarith
  have hN1 : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ ≤ 2 * (1 + R) * (4 * (t ^ 2 * R)) := by
    rw [norm_mul, norm_mul]
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left h1r (by norm_num)) h_step_55426 (norm_nonneg _)
      (by positivity)
  have hN2 : ‖4 * w * r‖ ≤ 4 * (2 * t) * R := by
    rw [norm_mul, norm_mul]
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hr (norm_nonneg _)
      (by positivity)
  have h_step_41736 : 2 * (1 + R) * (4 * (t ^ 2 * R)) ≤ 8 / 5 * (t * R) := by
    have h1 : t * (1 + R) ≤ 1 / 5 := by nlinarith
    nlinarith
  have hN : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r‖ ≤ 48 / 5 * (t * R) := by
    calc _ ≤ ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ + ‖4 * w * r‖ := norm_add_le _ _
      _ ≤ 48 / 5 * (t * R) := by linarith
  rw [eq, norm_div, norm_pow]
  have hd : (81 / 100 : ℝ) ≤ ‖1 - e * r‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem complex_norm_ne_zero_lem_13 (l : ℂ) (hl : l ≠ 0) (aux_sym_2961 : l ≠ 1) (T : (aux_sym_7379 l).toAffine.Point) (hT : T ≠ 0)
    (h_step_14262 : aux_sym_10735 T ≠ 0) (n : ℕ) (η : ℝ) (h_step_25833 : 0 ≤ η) (hK : 30 * (n : ℝ) ^ 2 * η ≤ 2)
    (he : ‖l * (aux_sym_10735 T)⁻¹ ^ 2‖ ≤ η ^ 2) (hw : ‖aux_decl_67 l * (aux_sym_10735 T)⁻¹‖ ≤ 2 * η) (i : ℕ)
    (hi : i + 1 ≤ n) :
    (2 * ‖aux_sym_7793 T i - (i : ℂ) ^ 2‖ ≤ (i : ℝ) * ((i : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        (i • T ≠ 0 → aux_sym_10735 (i • T) ≠ 0)) ∧
      (2 * ‖aux_sym_7793 T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2‖ ≤
          ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        ((i + 1) • T ≠ 0 → aux_sym_10735 ((i + 1) • T) ≠ 0)) ∧
      ‖(aux_sym_7793 T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2) - (aux_sym_7793 T i - (i : ℂ) ^ 2)‖ ≤
        (i : ℝ) * (30 * (n : ℝ) ^ 2 * η) := by
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using h_step_14262⟩, ?_⟩
    · rw [aux_lem_32596]; simp
    · rw [zero_add, aux_eq_lem_9635 T h_step_14262]; simp
    · rw [zero_add, aux_eq_lem_9635 T h_step_14262, aux_lem_32596]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨aux_sym_6640, h_step_38114⟩, hd⟩ := ih (by omega)
    have hn1 : ((k + 1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    have c1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have c2 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [c2] at hn1
    rw [c1] at aux_sym_6640
    have hK0 : 0 ≤ 30 * (n : ℝ) ^ 2 * η := by positivity
    have hR : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hrn : ‖aux_sym_7793 T (k + 1)‖ ≤ 2 * (n : ℝ) ^ 2 := by
      have h1 : ‖aux_sym_7793 T (k + 1)‖ ≤
          ‖aux_sym_7793 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ + ‖((k + 1 : ℕ) : ℂ) ^ 2‖ := by
        calc ‖aux_sym_7793 T (k + 1)‖ = ‖(aux_sym_7793 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) + ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
              rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      rw [complex_norm_eq_lem_41, c1] at h1
      nlinarith [norm_nonneg (aux_sym_7793 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)]
    have aux_sym_8036 : aux_sym_10735 ((k + 1) • T) * aux_sym_10735 T ≠ l := by
      intro h
      by_cases hx : aux_sym_10735 ((k + 1) • T) = 0
      · rw [hx, zero_mul] at h; exact hl h.symm
      · have h1 : l * (aux_sym_10735 T)⁻¹ ^ 2 * aux_sym_7793 T (k + 1) = 1 := by
          unfold aux_sym_7793
          have e : l * (aux_sym_10735 T)⁻¹ ^ 2 * (aux_sym_10735 T * (aux_sym_10735 ((k + 1) • T))⁻¹) =
              l / (aux_sym_10735 ((k + 1) • T) * aux_sym_10735 T) := by
            field_simp
            try ring
          rw [e, div_eq_one_iff_eq (mul_ne_zero hx h_step_14262)]
          exact h.symm
        have hlt : ‖l * (aux_sym_10735 T)⁻¹ ^ 2 * aux_sym_7793 T (k + 1)‖ < 1 := by
          rw [norm_mul]
          calc _ ≤ η ^ 2 * (2 * (n : ℝ) ^ 2) := mul_le_mul he hrn (norm_nonneg _) (by positivity)
            _ < 1 := by nlinarith
        rw [h1, norm_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := aux_ne_zero_lem_492 l hl aux_sym_2961 ((k + 1) • T) T hT h_step_14262 h_step_38114 aux_sym_8036
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have h_step_13168 : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have h_step_4366 : aux_sym_7793 T (k + 1 + 1) + aux_sym_7793 T k =
        aux_sym_3201 (l * (aux_sym_10735 T)⁻¹ ^ 2) (aux_decl_67 l * (aux_sym_10735 T)⁻¹) (aux_sym_7793 T (k + 1)) := by
      unfold aux_sym_7793; rw [e2, h_step_13168]; exact hrec
    have hE := norm_le_of_complex_lem_13 (l * (aux_sym_10735 T)⁻¹ ^ 2) (aux_decl_67 l * (aux_sym_10735 T)⁻¹) (aux_sym_7793 T (k + 1)) η (2 * (n : ℝ) ^ 2)
      hR h_step_25833 hrn he hw (by nlinarith)
    have key : (aux_sym_7793 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (aux_sym_7793 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) =
        ((aux_sym_7793 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) - (aux_sym_7793 T k - (k : ℂ) ^ 2)) +
          (aux_sym_3201 (l * (aux_sym_10735 T)⁻¹ ^ 2) (aux_decl_67 l * (aux_sym_10735 T)⁻¹) (aux_sym_7793 T (k + 1)) - 2 * (1 + aux_sym_7793 T (k + 1))) := by
      rw [← h_step_4366]; push_cast; ring
    have hdiff : ‖(aux_sym_7793 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
        (aux_sym_7793 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ ≤ ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by
      rw [key]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ (k : ℝ) * (30 * (n : ℝ) ^ 2 * η) + 15 * (2 * (n : ℝ) ^ 2) * η := add_le_add hd hE
        _ = ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by ring
    have h_step_35581 : ‖aux_sym_7793 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2‖ ≤
        ‖(aux_sym_7793 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (aux_sym_7793 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ +
          ‖aux_sym_7793 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
      calc _ = ‖((aux_sym_7793 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
            (aux_sym_7793 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)) + (aux_sym_7793 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ := by
              rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    refine ⟨⟨?_, h_step_38114⟩, ⟨?_, by rw [e2]; exact nz⟩, ?_⟩
    · rw [c1]; exact aux_sym_6640
    · rw [c2]; nlinarith
    · rw [c1]; exact hdiff

end

end aux_sym_8266.C.AuxNs4196

namespace aux_sym_8266.C

open WeierstrassCurve.Affine

theorem aux_lem_22969 : complexNormDef_40 := by
  intro l hl aux_sym_2961 T n hn h_step_29166 hT
  by_cases h_step_14262 : aux_sym_10735 T = 0
  · rw [h_step_14262, norm_zero]; positivity
  by_contra hcon
  have h_step_30065 : 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ < ‖aux_sym_10735 T‖ := lt_of_not_ge hcon
  have hm1 : (1 : ℝ) ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  have hx0 : 0 < ‖aux_sym_10735 T‖ := norm_pos_iff.mpr h_step_14262
  have hu : ‖(aux_sym_10735 T)⁻¹‖ = ‖aux_sym_10735 T‖⁻¹ := norm_inv _
  have hu0 : 0 ≤ ‖(aux_sym_10735 T)⁻¹‖ := norm_nonneg _
  have h_step_25833 : 0 ≤ max 1 ‖l‖ * ‖(aux_sym_10735 T)⁻¹‖ := by positivity
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(aux_sym_10735 T)⁻¹‖) ≤ 2 := by
    have e : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(aux_sym_10735 T)⁻¹‖) = (30 * (n : ℝ) ^ 2 * max 1 ‖l‖) / ‖aux_sym_10735 T‖ := by
      rw [hu]; field_simp
    rw [e, div_le_iff₀ hx0]
    nlinarith
  have he : ‖l * (aux_sym_10735 T)⁻¹ ^ 2‖ ≤ (max 1 ‖l‖ * ‖(aux_sym_10735 T)⁻¹‖) ^ 2 := by
    rw [norm_mul, norm_pow, mul_pow]
    have h1 : ‖l‖ ≤ max 1 ‖l‖ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hw : ‖aux_decl_67 l * (aux_sym_10735 T)⁻¹‖ ≤ 2 * (max 1 ‖l‖ * ‖(aux_sym_10735 T)⁻¹‖) := by
    rw [norm_mul, aux_decl_67, norm_neg]
    have h1 : ‖1 + l‖ ≤ 2 * max 1 ‖l‖ := by
      calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
        _ ≤ 2 * max 1 ‖l‖ := by rw [norm_one]; linarith
    calc ‖1 + l‖ * ‖(aux_sym_10735 T)⁻¹‖ ≤ 2 * max 1 ‖l‖ * ‖(aux_sym_10735 T)⁻¹‖ := mul_le_mul_of_nonneg_right h1 hu0
      _ = _ := by ring
  obtain ⟨-, ⟨h, -⟩, -⟩ := AuxNs4196.complex_norm_ne_zero_lem_13 l hl aux_sym_2961 T hT h_step_14262 n _ h_step_25833 hK he hw (n - 1) (by omega)
  rw [Nat.sub_add_cancel hn, AuxNs4196.aux_eq_zero_lem_1763 T n h_step_29166, zero_sub, norm_neg,
    AuxNs4196.complex_norm_eq_lem_41] at h
  have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hK hnn
  nlinarith

end aux_sym_8266.C
