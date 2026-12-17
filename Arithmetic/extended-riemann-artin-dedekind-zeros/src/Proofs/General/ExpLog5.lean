module
public import Proofs.General.AuxLemmas1405

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs38

open aux_sym_9833.AuxNs5789

def auxDef_13834 (γ e : ℝ) : ℕ := aux_sym_7688 γ e + 2

def auxDef_3862 (γ e : ℝ) (i : ℕ) : ℝ := (auxDef_13834 γ e : ℝ) ^ 2 - ((i : ℝ) + 1 / 2) ^ 2

def auxDef_7712 (γ e : ℝ) : ℝ := 1 - 1 / (2 * (auxDef_13834 γ e : ℝ) ^ 2)

namespace AuxNs432

theorem aux_le_lem_8425 {a b : ℝ} (h : b ≤ a) : max a 0 - max b 0 ≤ a - b := by
  have h1 : max a 0 ≤ max b 0 + (a - b) :=
    max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])
  linarith

theorem aux_eq_lem_7077 (γ e : ℝ) (N : ℕ) : aux_sym_338 γ e (N + 1) = aux_sym_153 γ e (aux_sym_338 γ e N) :=
  Function.iterate_succ_apply' (aux_sym_153 γ e) N 0

theorem aux_le_lem_3616 {γ e : ℝ} {om aux_sym_5885 : ℕ → ℝ} (h : om ≤ aux_sym_5885) (i : ℕ) :
    aux_sym_153 γ e aux_sym_5885 i - aux_sym_153 γ e om i ≤
      ((aux_sym_5885 (i - 1) - om (i - 1)) + 2 * (aux_sym_5885 i - om i) + (aux_sym_5885 (i + 1) - om (i + 1))) / 4 := by
  have hp : aux_sym_8356 γ aux_sym_5885 i - aux_sym_8356 γ om i = aux_sym_5885 (i - 1) - om (i - 1) := by
    unfold aux_sym_8356
    split_ifs with hi
    · subst hi
      simp
    · rfl
  have hX : auxDef_4841 γ e aux_sym_5885 i - auxDef_4841 γ e om i ≤ ((aux_sym_5885 (i - 1) - om (i - 1)) + (aux_sym_5885 i - om i)) / 2 := by
    unfold auxDef_4841
    have h1 := h i
    have h2 := h (i - 1)
    have := aux_le_lem_8425 (a := (aux_sym_8356 γ aux_sym_5885 i + aux_sym_5885 i) / 2 - e) (b := (aux_sym_8356 γ om i + om i) / 2 - e)
      (by linarith)
    linarith
  have hY : auxDef_2225 e aux_sym_5885 i - auxDef_2225 e om i ≤ ((aux_sym_5885 i - om i) + (aux_sym_5885 (i + 1) - om (i + 1))) / 2 := by
    unfold auxDef_2225
    have h1 := h i
    have h2 := h (i + 1)
    have := aux_le_lem_8425 (a := (aux_sym_5885 i + aux_sym_5885 (i + 1)) / 2 - e) (b := (om i + om (i + 1)) / 2 - e)
      (by linarith)
    linarith
  unfold aux_sym_153
  linarith

theorem aux_eq_lem_6656 (γ e : ℝ) : (auxDef_13834 γ e : ℝ) = aux_sym_7688 γ e + 2 := by
  simp only [auxDef_13834, Nat.cast_add, Nat.cast_ofNat]

theorem aux_le_lem_10220 (γ e : ℝ) (i : ℕ) : auxDef_3862 γ e i ≤ (auxDef_13834 γ e : ℝ) ^ 2 := by
  simp only [auxDef_3862]
  nlinarith [sq_nonneg ((i : ℝ) + 1 / 2)]

theorem aux_le_lem_282 {γ e : ℝ} {i : ℕ} (hi : i ≤ aux_sym_7688 γ e + 1) : 0 ≤ auxDef_3862 γ e i := by
  simp only [auxDef_3862, aux_eq_lem_6656]
  have hi' : (i : ℝ) ≤ aux_sym_7688 γ e + 1 := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ aux_sym_7688 γ e + 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ aux_sym_7688 γ e + 2)]

theorem aux_le_lem_6410 {γ e : ℝ} {i : ℕ} (hi : i ≤ aux_sym_7688 γ e) : 1 ≤ auxDef_3862 γ e i := by
  simp only [auxDef_3862, aux_eq_lem_6656]
  have hi' : (i : ℝ) ≤ aux_sym_7688 γ e := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ aux_sym_7688 γ e + 1 / 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  have h0 : (0 : ℝ) ≤ aux_sym_7688 γ e := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ aux_sym_7688 γ e + 1 / 2)]

theorem aux_lem_13310 (γ e : ℝ) (i : ℕ) :
    (auxDef_3862 γ e (i - 1) + 2 * auxDef_3862 γ e i + auxDef_3862 γ e (i + 1)) / 4 =
      auxDef_3862 γ e i - 1 / 2 := by
  rcases i with _ | i
  · simp only [auxDef_3862, zero_tsub, zero_add, Nat.cast_zero, Nat.cast_one]
    ring
  · simp only [auxDef_3862, Nat.add_sub_cancel]
    push_cast
    ring

theorem aux_le_lem_2315 (γ e : ℝ) : 0 ≤ auxDef_7712 γ e := by
  simp only [auxDef_7712, aux_eq_lem_6656]
  have h0 : (0 : ℝ) ≤ aux_sym_7688 γ e := by positivity
  have : 1 / (2 * ((aux_sym_7688 γ e : ℝ) + 2) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

theorem aux_le_lem_7130 (γ e : ℝ) (i : ℕ) :
    auxDef_3862 γ e i - 1 / 2 ≤ auxDef_7712 γ e * auxDef_3862 γ e i := by
  have hM : 0 < (auxDef_13834 γ e : ℝ) ^ 2 := by
    rw [aux_eq_lem_6656]
    positivity
  have hle := aux_le_lem_10220 γ e i
  have aux_sym_2075 : auxDef_3862 γ e i / (2 * (auxDef_13834 γ e : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have heq : auxDef_7712 γ e * auxDef_3862 γ e i =
      auxDef_3862 γ e i - auxDef_3862 γ e i / (2 * (auxDef_13834 γ e : ℝ) ^ 2) := by
    simp only [auxDef_7712]
    ring
  linarith

theorem aux_le_lem_7709 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) :
    ∀ i : ℕ, i ≤ aux_sym_7688 γ e + 1 →
      auxDef_5754 γ e i - aux_sym_338 γ e n i ≤ γ ^ 2 / (8 * e) * auxDef_7712 γ e ^ n * auxDef_3862 γ e i := by
  have hK : 0 ≤ γ ^ 2 / (8 * e) := div_nonneg (sq_nonneg γ) (by positivity)
  have hρ := aux_le_lem_2315 γ e
  induction n with
  | zero =>
    intro i hi
    by_cases hib : aux_sym_7688 γ e ≤ i
    · rw [aux_eq_zero_lem_1421 hib, aux_eq_zero_lem_305 hγ he 0 hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ 0)) (aux_le_lem_282 hi)
    · push_neg at hib
      have h_step_51110 : aux_sym_338 γ e 0 i = 0 := rfl
      rw [h_step_51110, sub_zero, pow_zero, mul_one]
      have hsq := aux_le_lem_7409 hγ he i
      have hm : max (γ - 4 * e * i) 0 ≤ γ := max_le (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) hγ
      have aux_sym_3668 : (max (γ - 4 * e * i) 0) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (le_max_right _ _) hm 2
      have hfix : auxDef_5754 γ e i ≤ γ ^ 2 / (8 * e) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact le_trans hfix (le_mul_of_one_le_right hK (aux_le_lem_6410 hib.le))
  | succ n ih =>
    intro i hi
    by_cases hib : aux_sym_7688 γ e ≤ i
    · rw [aux_eq_zero_lem_1421 hib, aux_eq_zero_lem_305 hγ he (n + 1) hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ _)) (aux_le_lem_282 hi)
    · push_neg at hib
      have ht := aux_le_lem_3616 (γ := γ) (e := e) (aux_le_lem_7108 hγ he n) i
      rw [aux_eq_lem_3115 hγ he] at ht
      rw [aux_eq_lem_7077]
      have h1 := ih (i - 1) (by omega)
      have h2 := ih i (by omega)
      have h3 := ih (i + 1) (by omega)
      have hm := aux_lem_13310 γ e i
      have hr := aux_le_lem_7130 γ e i
      have h_step_6205 : 0 ≤ γ ^ 2 / (8 * e) * auxDef_7712 γ e ^ n := mul_nonneg hK (pow_nonneg hρ n)
      calc auxDef_5754 γ e i - aux_sym_153 γ e (aux_sym_338 γ e n) i
          ≤ ((auxDef_5754 γ e (i - 1) - aux_sym_338 γ e n (i - 1)) + 2 * (auxDef_5754 γ e i - aux_sym_338 γ e n i) +
              (auxDef_5754 γ e (i + 1) - aux_sym_338 γ e n (i + 1))) / 4 := ht
        _ ≤ (γ ^ 2 / (8 * e) * auxDef_7712 γ e ^ n * auxDef_3862 γ e (i - 1) +
              2 * (γ ^ 2 / (8 * e) * auxDef_7712 γ e ^ n * auxDef_3862 γ e i) +
              γ ^ 2 / (8 * e) * auxDef_7712 γ e ^ n * auxDef_3862 γ e (i + 1)) / 4 := by linarith
        _ = γ ^ 2 / (8 * e) * auxDef_7712 γ e ^ n *
              ((auxDef_3862 γ e (i - 1) + 2 * auxDef_3862 γ e i + auxDef_3862 γ e (i + 1)) / 4) := by ring
        _ = γ ^ 2 / (8 * e) * auxDef_7712 γ e ^ n * (auxDef_3862 γ e i - 1 / 2) := by rw [hm]
        _ ≤ γ ^ 2 / (8 * e) * auxDef_7712 γ e ^ n * (auxDef_7712 γ e * auxDef_3862 γ e i) :=
            mul_le_mul_of_nonneg_left hr h_step_6205
        _ = γ ^ 2 / (8 * e) * auxDef_7712 γ e ^ (n + 1) * auxDef_3862 γ e i := by ring

end AuxNs432

open AuxNs432

theorem aux_le_lem_2022 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) {i : ℕ}
    (hi : i ≤ aux_sym_7688 γ e) :
    auxDef_5754 γ e i - aux_sym_338 γ e n i ≤ γ ^ 2 / (8 * e) * auxDef_7712 γ e ^ n * auxDef_3862 γ e i :=
  aux_le_lem_7709 hγ he n i (by omega)

def aux_sym_5742 (B : ℕ) : ℕ := ⌈2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4)⌉₊

namespace AuxNs432

theorem aux_le_lem_4488 {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (h_step_29846 : 0 ≤ γ)
    (h_step_43724 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : aux_sym_5742 B ≤ n) :
    auxDef_7712 γ e ^ n ≤ (24 * ((B : ℝ) + 4) ^ 4)⁻¹ := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  set N : ℝ := (auxDef_13834 γ e : ℝ) with h_step_50861
  have h_step_16038 : N = aux_sym_7688 γ e + 2 := aux_eq_lem_6656 γ e
  have hb : (aux_sym_7688 γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold aux_sym_7688
    exact Nat.floor_le (by have := div_nonneg h_step_29846 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have aux_sym_6804 : 0 < N := by rw [h_step_16038]; positivity
  have h_step_208 : N ≤ P := by rw [h_step_16038, hP]; linarith
  have h_step_19510 : N ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) h_step_208 2
  set x : ℝ := 1 / (2 * N ^ 2) with hx
  have h_step_16116 : 0 < 2 * N ^ 2 := mul_pos two_pos (pow_pos aux_sym_6804 2)
  have hx0 : 0 < x := by rw [hx]; exact div_pos one_pos h_step_16116
  have hρ : auxDef_7712 γ e = 1 - x := by simp only [auxDef_7712, hx, h_step_50861]
  have h_step_22640 : 0 ≤ 1 - x := hρ ▸ aux_le_lem_2315 γ e
  have h_step_6880 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have aux_sym_5406 : (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ h_step_22640 h_step_6880 n
  rw [← Real.exp_nat_mul] at aux_sym_5406
  have h_step_20804 : (1 : ℝ) ≤ 24 * P ^ 4 := by
    have : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have h_step_14704 : 0 ≤ Real.log (24 * P ^ 4) := Real.log_nonneg h_step_20804
  have hr : 2 * P ^ 2 * Real.log (24 * P ^ 4) ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (2 * P ^ 2 * Real.log (24 * P ^ 4))
    have h2 : (aux_sym_5742 B : ℝ) ≤ n := by exact_mod_cast hn
    unfold aux_sym_5742 at h2
    rw [← hP] at h2
    linarith
  have hL : Real.log (24 * P ^ 4) ≤ n * x := by
    rw [hx, mul_one_div, le_div_iff₀ h_step_16116]
    nlinarith [mul_le_mul_of_nonneg_left h_step_19510 h_step_14704]
  have aux_sym_4200 : Real.exp (n * -x) ≤ Real.exp (-Real.log (24 * P ^ 4)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at aux_sym_4200
  rw [hρ]
  exact le_trans aux_sym_5406 aux_sym_4200

theorem aux_le_lem_7453 {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (h_step_29846 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (h_step_43724 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : aux_sym_5742 B ≤ n) {i : ℕ}
    (hi : i ≤ aux_sym_7688 γ e) :
    γ ^ 2 * auxDef_7712 γ e ^ n * auxDef_3862 γ e i ≤ e ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  have h_step_5230 : 0 < P := by rw [hP]; positivity
  have hR := aux_le_lem_4488 hB he h_step_29846 h_step_43724 hn
  rw [← hP] at hR
  have h_step_1004 : 0 ≤ auxDef_3862 γ e i := aux_le_lem_282 (by omega)
  have hb : (aux_sym_7688 γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold aux_sym_7688
    exact Nat.floor_le (by have := div_nonneg h_step_29846 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have h_step_208 : (auxDef_13834 γ e : ℝ) ≤ P := by rw [aux_eq_lem_6656, hP]; linarith
  have h_step_36838 : auxDef_3862 γ e i ≤ P ^ 2 :=
    le_trans (aux_le_lem_10220 γ e i) (pow_le_pow_left₀ (by positivity) h_step_208 2)
  have s1 : γ ^ 2 * auxDef_7712 γ e ^ n * auxDef_3862 γ e i ≤ γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hR (sq_nonneg γ)) h_step_36838 h_step_1004 (by positivity)
  have s2 : γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 = γ ^ 2 / (24 * P ^ 2) := by
    field_simp
  have aux_sym_5187 : e ^ 2 = 1 / (2 * (B : ℝ) + 2) ^ 2 := by rw [he, div_pow, one_pow]
  have aux_sym_7098 : γ ^ 2 / (24 * P ^ 2) ≤ e ^ 2 := by
    rw [aux_sym_5187, div_le_div_iff₀ (by positivity) (by positivity)]
    have h_step_49831 : γ ^ 2 ≤ 49 / 9 := by nlinarith
    have h_step_21208 : (2 * (B : ℝ) + 2) ^ 2 ≤ 4 * P ^ 2 := by rw [hP]; nlinarith
    have := mul_le_mul_of_nonneg_right h_step_49831 (sq_nonneg (2 * (B : ℝ) + 2))
    nlinarith [sq_nonneg P]
  linarith

end AuxNs432

theorem aux_le_lem_295 {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (h_step_29846 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (h_step_43724 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : aux_sym_5742 B ≤ n) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2) - e) 0) ^ 2 ≤ 8 * e * aux_sym_338 γ e n i ∧
      8 * e * aux_sym_338 γ e n i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have h_step_53782 : 0 ≤ aux_sym_338 γ e n i := aux_le_lem_8776 γ e n i
  refine ⟨?_, le_trans (mul_le_mul_of_nonneg_left (aux_le_lem_7108 h_step_29846 he0 n i) (by positivity))
    (aux_le_lem_7409 h_step_29846 he0 i)⟩
  have hsq := aux_le_lem_5839 h_step_29846 he0 i
  by_cases hae : γ - 4 * e * (i + 1 / 2) - e ≤ 0
  · rw [max_eq_right hae]
    nlinarith
  · push_neg at hae
    have ha : 0 ≤ γ - 4 * e * (i + 1 / 2) := by linarith
    rw [max_eq_left hae.le]
    rw [max_eq_left ha] at hsq
    by_cases hib : i ≤ aux_sym_7688 γ e
    · have hr := aux_le_lem_2022 h_step_29846 he0 n hib
      have h_step_19785 := aux_le_lem_7453 hB he h_step_29846 hγ h_step_43724 hn hib
      have h_step_39522 : 8 * e * (γ ^ 2 / (8 * e)) = γ ^ 2 := by field_simp
      have h_step_21241 : 8 * e * (auxDef_5754 γ e i - aux_sym_338 γ e n i) ≤
          γ ^ 2 * auxDef_7712 γ e ^ n * auxDef_3862 γ e i := by
        calc 8 * e * (auxDef_5754 γ e i - aux_sym_338 γ e n i)
            ≤ 8 * e * (γ ^ 2 / (8 * e) * auxDef_7712 γ e ^ n * auxDef_3862 γ e i) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ = 8 * e * (γ ^ 2 / (8 * e)) * (auxDef_7712 γ e ^ n * auxDef_3862 γ e i) := by ring
          _ = γ ^ 2 * auxDef_7712 γ e ^ n * auxDef_3862 γ e i := by rw [h_step_39522]; ring
      nlinarith [mul_nonneg he0.le hae.le]
    · push_neg at hib
      rw [aux_eq_zero_lem_1421 hib.le, mul_zero] at hsq
      nlinarith

end aux_sym_9833.AuxNs38
