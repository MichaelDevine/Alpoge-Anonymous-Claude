import Proofs.PowerSeries.PowerSeriesFinsetCoeff4

noncomputable section

open PowerSeries Finset

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.AuxNs4643

open PowerSeriesFinsetNs

variable {R : Type} [CommRing R] {ν : RingSeminorm R} {r : ℝ}

private theorem power_series_eq_zero_lem_2 (N : ℕ) : auxDef_8776 ν r N (0 : PowerSeries R) = 0 := by
  simp [auxDef_8776]

private theorem le_of_power_series_lem_23 (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R}
    (hp : constantCoeff p = 0) (hq : constantCoeff q = 0) :
    auxDef_8776 ν r (N + 1) (p * q) ≤ auxDef_8776 ν r N p * auxDef_8776 ν r N q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, eq_of_power_series_lem_26]
  cases N with
  | zero =>
    have h0 : ∀ s : PowerSeries R, auxDef_8776 ν r 0 (X * s) = 0 := fun s => by
      simp [auxDef_8776, coeff_zero_X_mul]
    rw [h0, h0]; simp
  | succ N =>
    rw [eq_of_power_series_lem_26, eq_of_power_series_lem_26, eq_of_power_series_lem_26]
    calc r * (r * auxDef_8776 ν r N (p' * q'))
        ≤ r * (r * (auxDef_8776 ν r N p' * auxDef_8776 ν r N q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_power_series_lem_3 (ν := ν) hr N p' q') hr) hr
      _ = r * auxDef_8776 ν r N p' * (r * auxDef_8776 ν r N q') := by ring

private theorem le_of_power_series_lem (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R} {x y : ℝ}
    (hp : auxDef_8776 ν r N (p - 1) ≤ x) (hq : auxDef_8776 ν r N (q - 1) ≤ y) :
    auxDef_8776 ν r N (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := le_of_power_series_lem_14 (ν := ν) hr N (p - 1)
  have h0q := le_of_power_series_lem_14 (ν := ν) hr N (q - 1)
  have e : p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) := by ring
  have h1 := le_of_power_series_lem_24 (ν := ν) hr N ((p - 1) * (q - 1) + (p - 1)) (q - 1)
  have h2 := le_of_power_series_lem_24 (ν := ν) hr N ((p - 1) * (q - 1)) (p - 1)
  have h3 := le_of_power_series_lem_3 (ν := ν) hr N (p - 1) (q - 1)
  have hx : 0 ≤ x := h0p.trans hp
  have h4 := mul_le_mul hp hq h0q hx
  rw [e]
  linarith

private theorem le_of_power_series_lem_9 (hr : 0 ≤ r) (N : ℕ) {p : PowerSeries R} {x : ℝ}
    (hp : auxDef_8776 ν r N (p - 1) ≤ x) (n : ℕ) : auxDef_8776 ν r N (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
  induction n with
  | zero => simp [power_series_eq_zero_lem_2]
  | succ n ih =>
    rw [pow_succ]
    have := le_of_power_series_lem (ν := ν) hr N ih hp
    calc auxDef_8776 ν r N (p ^ n * p - 1) ≤ (1 + ((1 + x) ^ n - 1)) * (1 + x) - 1 := this
      _ = (1 + x) ^ (n + 1) - 1 := by ring

private theorem aux_le_lem_9564 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 2 * n * x ≤ 1) : (1 + x) ^ n ≤ 1 + 2 * n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have h1 : 2 * n * x ≤ 1 := by nlinarith
    have := ih h1
    rw [pow_succ]
    nlinarith

private theorem sum_le_lem_432 {q : ℝ} (aux_sym_2439 : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q := by
  have key : ∀ n : ℕ, ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q - 2 * q ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h1 : 0 ≤ q ^ (n + 1) := pow_nonneg aux_sym_2439 _
      have h2 : q ^ (n + 1 + 1) = q * q ^ (n + 1) := by ring
      nlinarith
  have := key n
  have : 0 ≤ q ^ (n + 1) := pow_nonneg aux_sym_2439 _
  linarith

private theorem coeff_eq_zero_of_power_series_lem_5 (W : PowerSeries R) {m k : ℕ} (h : m < k) : coeff m ((X * W) ^ k) = 0 := by
  rw [mul_pow, coeff_X_pow_mul']
  split_ifs with h'
  · omega
  · rfl

theorem le_of_power_series_coeff_lem (ν : RingSeminorm R) (hν : ν 1 ≤ 1) {a : ℕ} (ha : 0 < a) {t : R}
    (hat : (a : R) * t = 1) {T M B : ℝ} (hT : ν t ≤ T) (aux_sym_9572 : 1 ≤ T) (hM : 1 ≤ M) (hB : 1 ≤ B)
    {W E : PowerSeries R} (hW : constantCoeff W = 1) (hE : ∀ k, ν (coeff k E) ≤ M * B ^ k)
    (heq : ∀ n, coeff n (W ^ a) = coeff n (∑ k ∈ range (n + 1), C (coeff k E) * (X * W) ^ k)) (N : ℕ) :
    auxDef_8776 ν (1 / (32 * a ^ 2 * T ^ 2 * M * B)) N (W - 1) ≤ 1 / 2 := by
  have aux_sym_4153 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_7333 : 0 < M := by linarith
  have hB0 : 0 < B := by linarith
  have aux_sym_8200 : (1 : ℝ) ≤ a ^ 2 * T ^ 2 * M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_4153) (one_le_pow₀ aux_sym_9572)) hM
  obtain ⟨r, h_step_7004⟩ : ∃ r : ℝ, r = 1 / (32 * a ^ 2 * T ^ 2 * M * B) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [h_step_7004]; positivity
  obtain ⟨η, h_step_4823⟩ : ∃ η : ℝ, η = 1 / (4 * a ^ 2 * T) := ⟨_, rfl⟩
  have h_step_25833 : 0 < η := by rw [h_step_4823]; positivity
  have h_step_22780 : (1 : ℝ) ≤ a * T := one_le_mul_of_one_le_of_one_le aux_sym_4153 aux_sym_9572
  have h_step_29774 : η ≤ 1 / 2 := by
    rw [h_step_4823, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h_step_11216 : 2 * a * η ≤ 1 := by
    rw [h_step_4823, mul_one_div, div_le_one (by positivity)]
    nlinarith
  have h_step_33202 : 2 * B * r ≤ 1 / 2 := by
    rw [h_step_7004, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨x, h_step_20676⟩ : ∃ x, x = W - 1 := ⟨_, rfl⟩
  have hx0 : constantCoeff x = 0 := by rw [h_step_20676]; simp [hW]
  have he0 : coeff 0 E = 1 := by
    have h := heq 0
    rw [sum_range_one, pow_zero, mul_one, coeff_zero_C, coeff_zero_eq_constantCoeff_apply, map_pow, hW,
      one_pow] at h
    exact h.symm
  obtain ⟨S, h_step_25761⟩ : ∃ S, S = ∑ j ∈ range a, (W ^ j - 1) := ⟨_, rfl⟩
  have hS0 : constantCoeff S = 0 := by rw [h_step_25761]; simp [hW]
  have aux_sym_8526 : C (a : R) * x = (W ^ a - 1) - x * S := by
    rw [← geom_sum_mul W a, h_step_25761, sum_sub_distrib, sum_const, card_range, h_step_20676, map_natCast, nsmul_eq_mul,
      mul_one]
    ring
  have hsum : ∀ m n', m ≤ n' → coeff m (∑ k ∈ range n', C (coeff (k + 1) E) * (X * W) ^ (k + 1)) =
      coeff m (∑ k ∈ range m, C (coeff (k + 1) E) * (X * W) ^ (k + 1)) := by
    intro m n' hn'
    rw [map_sum, map_sum]
    symm
    apply sum_subset (range_subset_range.mpr hn')
    intro k _ hk'
    rw [coeff_C_mul, coeff_eq_zero_of_power_series_lem_5 W (by simp at hk'; omega), mul_zero]
  have h_step_7219 : ∀ n, ∀ m ≤ n + 1, coeff m x =
      coeff m (C t * (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S)) := by
    intro n m hm
    have hG : coeff m (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) = coeff m (W ^ a - 1) := by
      rw [hsum m (n + 1) hm, map_sub, heq m, sum_range_succ', pow_zero, mul_one, he0, map_one, map_add, add_sub_cancel_right]
    have h_step_16967 := congrArg (coeff m) aux_sym_8526
    rw [coeff_C_mul, map_sub] at h_step_16967
    rw [coeff_C_mul, map_sub, hG, ← h_step_16967, ← mul_assoc, mul_comm t, hat, one_mul]
  have key : ∀ n, auxDef_8776 ν r n x ≤ η := by
    intro n
    induction n with
    | zero =>
      rw [auxDef_8776, sum_range_one, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, hx0, map_zero]
      exact h_step_25833.le
    | succ n ih =>
      have h_step_2295 : auxDef_8776 ν r n W ≤ 2 := by
        have h1 := le_of_power_series_lem_24 (ν := ν) hr0.le n 1 x
        rw [show (1 : PowerSeries R) + x = W by rw [h_step_20676]; ring] at h1
        have h2 := aux_le_lem_6888 (ν := ν) (r := r) hν n
        linarith
      have hSn : auxDef_8776 ν r n S ≤ 1 / (2 * T) := by
        have h1 := sum_le_of_power_series_finset_lem (ν := ν) hr0.le n (range a) (fun j => W ^ j - 1)
        have h2 : ∀ j ∈ range a, auxDef_8776 ν r n (W ^ j - 1) ≤ 2 * a * η := by
          intro j hj
          have h3 := le_of_power_series_lem_9 (ν := ν) hr0.le n (p := W) (x := η) (by rw [← h_step_20676]; exact ih) j
          have aux_sym_5406 : (1 + η) ^ j ≤ (1 + η) ^ a := pow_le_pow_right₀ (by linarith) (mem_range.mp hj).le
          have hb := aux_le_lem_9564 h_step_25833.le a h_step_11216
          linarith
        calc auxDef_8776 ν r n S ≤ ∑ j ∈ range a, auxDef_8776 ν r n (W ^ j - 1) := by rw [h_step_25761]; exact h1
          _ ≤ ∑ j ∈ range a, 2 * a * η := sum_le_sum h2
          _ = a * (2 * a * η) := by rw [sum_const, card_range, nsmul_eq_mul]
          _ = 1 / (2 * T) := by rw [h_step_4823]; field_simp; ring
      have hxS : auxDef_8776 ν r (n + 1) (x * S) ≤ η * (1 / (2 * T)) :=
        (le_of_power_series_lem_23 (ν := ν) hr0.le n hx0 hS0).trans
          (mul_le_mul ih hSn (le_of_power_series_lem_14 (ν := ν) hr0.le n S) h_step_25833.le)
      have h_step_49339 : auxDef_8776 ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) ≤
          4 * M * B * r := by
        calc _ ≤ ∑ k ∈ range (n + 1), auxDef_8776 ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1)) :=
              sum_le_of_power_series_finset_lem (ν := ν) hr0.le _ _ _
          _ ≤ ∑ k ∈ range (n + 1), M * (2 * B * r) ^ (k + 1) := by
              apply sum_le_sum
              intro k _
              have h1 := le_of_power_series_lem_20 (ν := ν) hr0.le (n + 1) (coeff (k + 1) E) ((X * W) ^ (k + 1))
              have h2 := le_of_power_series_lem_17 (ν := ν) hr0.le n (j := k + 1) (by omega) (W ^ (k + 1))
              rw [← mul_pow] at h2
              have h3 := le_of_power_series_lem_19 (ν := ν) hν hr0.le n (k + 1) W
              have h4 : auxDef_8776 ν r n W ^ (k + 1) ≤ 2 ^ (k + 1) :=
                pow_le_pow_left₀ (le_of_power_series_lem_14 (ν := ν) hr0.le n W) h_step_2295 _
              have aux_sym_10106 : 0 ≤ auxDef_8776 ν r (n + 1) ((X * W) ^ (k + 1)) := le_of_power_series_lem_14 (ν := ν) hr0.le _ _
              calc auxDef_8776 ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1))
                  ≤ ν (coeff (k + 1) E) * auxDef_8776 ν r (n + 1) ((X * W) ^ (k + 1)) := h1
                _ ≤ (M * B ^ (k + 1)) * (r ^ (k + 1) * 2 ^ (k + 1)) :=
                    mul_le_mul (hE (k + 1))
                      (h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) (pow_nonneg hr0.le _))) aux_sym_10106
                      (by positivity)
                _ = M * (2 * B * r) ^ (k + 1) := by ring
          _ = M * ∑ k ∈ range (n + 1), (2 * B * r) ^ (k + 1) := by rw [mul_sum]
          _ ≤ M * (2 * (2 * B * r)) :=
              mul_le_mul_of_nonneg_left (sum_le_lem_432 (by positivity) h_step_33202 _) aux_sym_7333.le
          _ = 4 * M * B * r := by ring
      have aux_sym_5024 : auxDef_8776 ν r (n + 1) x ≤ T * (4 * M * B * r + η * (1 / (2 * T))) := by
        rw [eq_of_power_series_coeff_lem (ν := ν) (h_step_7219 n)]
        calc _ ≤ ν t * auxDef_8776 ν r (n + 1)
                (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S) :=
              le_of_power_series_lem_20 (ν := ν) hr0.le _ _ _
          _ ≤ T * (auxDef_8776 ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) +
                auxDef_8776 ν r (n + 1) (x * S)) :=
              mul_le_mul hT (le_of_power_series_lem_2 (ν := ν) hr0.le _ _ _) (le_of_power_series_lem_14 (ν := ν) hr0.le _ _) aux_sym_4786.le
          _ ≤ T * (4 * M * B * r + η * (1 / (2 * T))) :=
              mul_le_mul_of_nonneg_left (add_le_add h_step_49339 hxS) aux_sym_4786.le
      have aux_sym_1515 : T * (4 * M * B * r + η * (1 / (2 * T))) = η := by
        rw [h_step_7004, h_step_4823]; field_simp; ring
      linarith
  rw [← h_step_7004, ← h_step_20676]
  exact (key N).trans h_step_29774

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.AuxNs4643
