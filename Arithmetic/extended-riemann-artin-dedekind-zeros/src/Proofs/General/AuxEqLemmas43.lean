module
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Measure.MeasurePolySubmoduleLe
public import Proofs.Measure.MeasurePolyMatrix14

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

section Line
variable {K : Type} [Field K]

theorem aux_eq_lem_15342 {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) {x y : OnePoint K}
    (hx : a * (aux_sym_10033.aux_sym_283 x).1 + b * (aux_sym_10033.aux_sym_283 x).2 = 0) (hy : a * (aux_sym_10033.aux_sym_283 y).1 + b * (aux_sym_10033.aux_sym_283 y).2 = 0) : x = y := by
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      exfalso
      simp [aux_sym_10033.aux_sym_283] at hx hy
      rcases hab with h | h
      · exact h hx
      · exact h (by simpa [hx] using hy)
  | coe u =>
    induction y using OnePoint.rec with
    | infty =>
      exfalso
      simp [aux_sym_10033.aux_sym_283] at hx hy
      rcases hab with h | h
      · exact h hy
      · exact h (by simpa [hy] using hx)
    | coe w =>
      simp [aux_sym_10033.aux_sym_283] at hx hy
      have ha : a ≠ 0 := by
        rintro rfl
        rcases hab with h | h
        · exact h rfl
        · exact h (by simpa using hx)
      have hm : a * (u - w) = 0 := by linear_combination hx - hy
      have huw := (mul_eq_zero.1 hm).resolve_left ha
      rw [sub_eq_zero] at huw
      rw [huw]

theorem aux_ne_zero_lem_933 {s : OnePoint K} {q₁ q₂ : K} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (h : (aux_sym_10033.aux_sym_283 s).1 * q₂ = (aux_sym_10033.aux_sym_283 s).2 * q₁) : ∃ c : K, c ≠ 0 ∧ aux_sym_10033.aux_sym_283 s = c • (q₁, q₂) := by
  induction s using OnePoint.rec with
  | infty =>
    simp [aux_sym_10033.aux_sym_283] at h
    have h1 : q₁ ≠ 0 := by
      rcases hq with hq | hq
      · exact hq
      · exact absurd h hq
    refine ⟨q₁⁻¹, inv_ne_zero h1, ?_⟩
    simp [aux_sym_10033.aux_sym_283, h, h1]
  | coe u =>
    simp [aux_sym_10033.aux_sym_283] at h
    have h2 : q₂ ≠ 0 := by
      intro h2
      rcases hq with hq | hq
      · exact hq (by rw [← h, h2, mul_zero])
      · exact hq h2
    refine ⟨q₂⁻¹, inv_ne_zero h2, ?_⟩
    simp only [aux_sym_10033.aux_sym_283, OnePoint.elim_some, Prod.smul_mk, smul_eq_mul]
    ext
    · simp only
      rw [← h]
      field_simp
    · simp only
      field_simp

theorem aux_eq_lem_576 [Infinite K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) (q : K × K) {c : K} (hc : c ≠ 0) :
    D.aux_sym_228.aux_sym_347 (c • q) = D.aux_sym_228.aux_sym_347 q := by
  apply aux_sym_6440.ext
  funext a
  simp only [aux_sym_10033.AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662]
  exact aux_sym_10033.AuxNs4727.aux_eq_lem_6979 _ q hc

theorem aux_eq_lem_8785 [Infinite K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) {q : K × K} (hq : D.aux_sym_10349 q) :
    D.aux_sym_228.aux_sym_347 q = D.aux_sym_347 q := by
  apply aux_sym_6440.ext
  funext a
  simp only [aux_sym_10033.AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662, D.aux_eq_lem_9223 hq]
  exact D.aux_eq_lem_3714 _ hq

end Line

theorem aux_le_lem_6154 {S δ r X Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hr0 : 0 ≤ r) (hr : r ≤ S)
    (hX : X ≤ 2 * S * (S + 6000 * S ^ 3)) (hΛ : S ^ 20 ≤ Λ) : 16 * r * X / δ ^ 2 / (1 * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [one_mul, div_div, div_le_iff₀ (by positivity)]
  have h_step_21983 : (10 : ℝ) ^ 24 ≤ S ^ 12 := by
    calc (10 : ℝ) ^ 24 = 100 ^ 12 := by norm_num
      _ ≤ S ^ 12 := pow_le_pow_left₀ (by norm_num) hS 12
  have h_step_9775 : 1 ≤ S ^ 3 * δ ^ 3 := by
    have h1 : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ (S * δ) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = S ^ 3 * δ ^ 3 := by ring
  have hrX : 16 * r * X ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by
    rcases le_or_gt X 0 with h_step_54353 | h_step_54353
    · have : 16 * r * X ≤ 0 := by nlinarith
      have : 0 ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by positivity
      linarith
    · have h1 : 16 * r * X ≤ 16 * S * X := by nlinarith
      have h2 : 16 * S * X ≤ 16 * S * (2 * S * (S + 6000 * S ^ 3)) := by nlinarith
      linarith
  have aux_sym_8159 : 16 * S * (2 * S * (S + 6000 * S ^ 3)) ≤ S ^ 17 := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := by nlinarith
    have h5 : 16 * S * (2 * S * (S + 6000 * S ^ 3)) ≤ 192032 * S ^ 5 := by nlinarith [pow_pos hS0 3, pow_pos hS0 5]
    have aux_sym_10106 : 192032 * S ^ 5 ≤ S ^ 12 * S ^ 5 := by nlinarith [pow_pos hS0 5]
    calc _ ≤ 192032 * S ^ 5 := h5
      _ ≤ S ^ 12 * S ^ 5 := aux_sym_10106
      _ = S ^ 17 := by ring
  have hfin : S ^ 17 ≤ δ * (δ ^ 2 * Λ) := by
    calc S ^ 17 = S ^ 20 / S ^ 3 := by rw [eq_div_iff (by positivity)]; ring
      _ ≤ Λ / S ^ 3 := by gcongr
      _ ≤ Λ * δ ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      _ = δ * (δ ^ 2 * Λ) := by ring
  linarith

end aux_sym_9833
