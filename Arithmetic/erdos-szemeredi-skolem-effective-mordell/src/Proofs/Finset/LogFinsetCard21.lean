module
public import Proofs.Finset.LogFinsetSum3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.LogFinsetNs2
open Finset Real LogFinsetNs3

def auxDef_596 (a b : ℝ) : ℝ := negMulLog a + negMulLog b - negMulLog (a + b)

def logDef_126 (ε θ : ℝ) : Prop :=
  0 < θ ∧ θ ≤ 1 / 16 ∧ 3 * logDef_113 (2 * θ) ≤ ε / 1024 ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
    Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ) ∧ θ / τ + 2 * θ ≤ 1 / 2 ∧
    2 * logDef_113 (θ / τ + 2 * θ) ≤ ε / 256

private theorem log_le_lem_651 {a s q : ℝ} (ha : 0 ≤ a) (aux_sym_10975 : a ≤ s) (hq : 0 < q) :
    a * Real.log s + a * Real.log q - a * Real.log a ≤ q * s - a := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    simp only [zero_mul, add_zero, sub_zero, sub_self]
    exact mul_nonneg hq.le aux_sym_10975
  · have hs : 0 < s := lt_of_lt_of_le h aux_sym_10975
    have key : Real.log (q * s / a) ≤ q * s / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) h.ne', Real.log_mul hq.ne' hs.ne'] at key
    have h2 := mul_le_mul_of_nonneg_left key ha
    have e : a * (q * s / a - 1) = q * s - a := by field_simp
    rw [e] at h2
    nlinarith [h2]

private theorem log_le_lem_276 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log a ≤ a * Real.log (a + b) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) ha

private theorem log_le_lem_261 {q : ℝ} (aux_sym_2439 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    Real.log (1 / (1 - q)) ≤ 2 * q := by
  have h1 : 0 < 1 - q := by linarith
  have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1)
  have h3 : 1 / (1 - q) - 1 = q / (1 - q) := by field_simp; ring
  have h4 : q / (1 - q) ≤ 2 * q := by rw [div_le_iff₀ h1]; nlinarith
  linarith

theorem log_le_lem_517 {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (aux_sym_2439 : 0 < q) (aux_sym_1386 : q < 1) :
    auxDef_596 a b ≤ a * Real.log (1 / q) + b * Real.log (1 / (1 - q)) := by
  have h1 := log_le_lem_651 ha (le_add_of_nonneg_right hb) aux_sym_2439
  have h2 := log_le_lem_651 hb (le_add_of_nonneg_left ha) (sub_pos.mpr aux_sym_1386)
  unfold auxDef_596
  simp only [Real.negMulLog, one_div, Real.log_inv]
  nlinarith [h1, h2]

theorem aux_le_lem_3244 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ auxDef_596 a b := by
  have h1 := log_le_lem_276 ha hb
  have h2 := log_le_lem_276 hb ha
  rw [add_comm b a] at h2
  unfold auxDef_596
  simp only [Real.negMulLog]
  nlinarith [h1, h2]

private theorem sum_le_of_finset_card_lem_5 {θ p m : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (C D : ℤ → ℝ)
    (aux_sym_9176 : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (h_step_48837 : ∀ k ∈ s, D k ≤ m) (h_step_54337 : 0 < θ)
    (hθ : θ ≤ 1 / 16) (hp : 0 < p) (aux_sym_6094 : p ≤ m) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p) :
    ∑ k ∈ s, auxDef_596 (C k) (D k) ≤ 2 * n * (logDef_113 (2 * θ) * (m * logDef_113 (p / m))) := by
  have hm : 0 < m := lt_of_lt_of_le hp aux_sym_6094
  set q := 2 * θ * p / m with hq
  have aux_sym_2439 : 0 < q := by positivity
  have aux_sym_1386 : q ≤ 2 * θ := by rw [hq, div_le_iff₀ hm]; nlinarith
  have h_step_7959 : Real.log (1 / (1 - q)) ≤ 2 * q := log_le_lem_261 aux_sym_2439.le (by linarith)
  have hL : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by rw [le_div_iff₀ aux_sym_2439]; linarith)
  have step : ∀ k ∈ s, auxDef_596 (C k) (D k) ≤ C k * Real.log (1 / q) + m * (2 * q) := by
    intro k hk
    have h1 := log_le_lem_517 (aux_sym_9176 k hk) (hD0 k hk) aux_sym_2439 (by linarith)
    have h2 : D k * Real.log (1 / (1 - q)) ≤ m * (2 * q) :=
      (mul_le_mul_of_nonneg_left h_step_7959 (hD0 k hk)).trans
        (mul_le_mul_of_nonneg_right (h_step_48837 k hk) (by positivity))
    linarith
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hsum : ∑ k ∈ s, auxDef_596 (C k) (D k) ≤ (2 * n * θ * p) * Real.log (1 / q) + n * (m * (2 * q)) := by
    calc ∑ k ∈ s, auxDef_596 (C k) (D k) ≤ ∑ k ∈ s, (C k * Real.log (1 / q) + m * (2 * q)) := sum_le_sum step
      _ = (∑ k ∈ s, C k) * Real.log (1 / q) + n * (m * (2 * q)) := by
          rw [sum_add_distrib, ← sum_mul, sum_const, hs, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have aux_sym_1714 : m * (2 * q) = 4 * θ * p := by rw [hq]; field_simp; ring
  have h_step_28299 : Real.log (1 / q) = -Real.log (2 * θ) + (Real.log m - Real.log p) := by
    rw [one_div, Real.log_inv, hq, Real.log_div (by positivity) hm.ne', Real.log_mul (by positivity) hp.ne']
    ring
  have hφ1 : logDef_113 (2 * θ) = 2 * θ * (1 + -Real.log (2 * θ)) := by unfold logDef_113; ring
  have hφ2 : m * logDef_113 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold logDef_113
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have aux_sym_9303 : 0 ≤ -Real.log (2 * θ) := by
    have : Real.log (2 * θ) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
    linarith
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp aux_sym_6094
    linarith
  rw [hφ1, hφ2]
  rw [aux_sym_1714, h_step_28299] at hsum
  set L1 := -Real.log (2 * θ)
  set L2 := Real.log m - Real.log p
  have hA : 0 ≤ (n : ℝ) * θ * p * (L1 + L2) := by positivity
  have hB : 0 ≤ (n : ℝ) * θ * p * (L1 * L2) := by positivity
  nlinarith [hA, hB]

private theorem sum_le_of_log_finset_lem {ε θ τ p m w : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (A B : ℤ → ℝ)
    (h_step_37854 : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k) (h_step_35244 : ∀ k ∈ s, A k ≤ p) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1)
    (h_step_54337 : 0 < θ) (hθ : θ ≤ 1 / 16) (h_step_31128 : 0 < τ) (aux_sym_5417 : Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ))
    (hξ : θ / τ + 2 * θ ≤ 1 / 2) (h_step_31833 : 2 * logDef_113 (θ / τ + 2 * θ) ≤ ε / 256) (hp : 0 < p)
    (aux_sym_6094 : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, auxDef_596 (A k) (B k) ≤ ε / 256 * n * (m * logDef_113 (p / m) + 2 * (m * w)) := by
  have hm : 0 < m := lt_of_lt_of_le hp aux_sym_6094
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hφ2 : m * logDef_113 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold logDef_113
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp aux_sym_6094
    linarith
  have h_step_54013 : ∀ c : ℝ, 0 ≤ c → ∑ k ∈ s, A k * c ≤ n * p * c := by
    intro c hc
    calc ∑ k ∈ s, A k * c ≤ ∑ k ∈ s, p * c := sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (h_step_35244 k hk) hc
      _ = n * p * c := by rw [sum_const, hs, nsmul_eq_mul]; ring
  rw [hφ2]
  rcases le_or_gt p (τ * m) with h_step_41736 | h_step_37040
  ·
    set o := ε / 256 with ho
    have h_step_6475 : 0 < o := by positivity
    have h_step_6791 : o ≤ 1 / 2 := by rw [ho]; linarith
    have hinv : 1 / o = 256 / ε := by rw [ho]; field_simp
    have hlo : Real.log (1 / (1 - o)) ≤ 2 * o := log_le_lem_261 h_step_6475.le h_step_6791
    have h_step_17229 : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have step : ∀ k ∈ s, auxDef_596 (A k) (B k) ≤ A k * Real.log (256 / ε) + B k * (2 * o) := by
      intro k hk
      have h1 := log_le_lem_517 (h_step_37854 k hk) (hB0 k hk) h_step_6475 (by linarith)
      rw [hinv] at h1
      have h2 := mul_le_mul_of_nonneg_left hlo (hB0 k hk)
      linarith
    have hsum : ∑ k ∈ s, auxDef_596 (A k) (B k) ≤ n * p * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by
      calc ∑ k ∈ s, auxDef_596 (A k) (B k) ≤ ∑ k ∈ s, (A k * Real.log (256 / ε) + B k * (2 * o)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact h_step_54013 _ h_step_17229
    have h_step_43447 : Real.log (1 / τ) ≤ Real.log m - Real.log p := by
      rw [← Real.log_div hm.ne' hp.ne']
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ h_step_31128 hp]; linarith
    have aux_sym_7039 : p * Real.log (256 / ε) ≤ o * (p * (Real.log m - Real.log p)) := by
      have := mul_le_mul_of_nonneg_left (aux_sym_5417.trans (mul_le_mul_of_nonneg_left h_step_43447 h_step_6475.le)) hp.le
      linarith
    have aux_sym_4104 := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ 2 * o)
    have e1 := mul_le_mul_of_nonneg_left aux_sym_7039 hN
    have e2 : (n : ℝ) * θ * p * o ≤ n * p * o / 16 := by
      have : 0 ≤ (n : ℝ) * p * o := by positivity
      nlinarith
    have aux_sym_7858 : 0 ≤ (n : ℝ) * p * o := by positivity
    nlinarith [e1, e2, aux_sym_7858, aux_sym_4104, hsum]
  ·
    set ξ := θ / τ + 2 * θ with h_step_39748
    have h_step_12211 : 0 < ξ := by positivity
    have h_step_38867 : Real.log (1 / (1 - ξ)) ≤ 2 * ξ := log_le_lem_261 h_step_12211.le hξ
    have h_step_17229 : 0 ≤ Real.log (1 / ξ) := Real.log_nonneg (by rw [le_div_iff₀ h_step_12211]; linarith)
    have step : ∀ k ∈ s, auxDef_596 (A k) (B k) ≤ A k * (2 * ξ) + B k * Real.log (1 / ξ) := by
      intro k hk
      have h1 := log_le_lem_517 (h_step_37854 k hk) (hB0 k hk) (by linarith : (0 : ℝ) < 1 - ξ) (by linarith)
      rw [sub_sub_cancel] at h1
      have h2 := mul_le_mul_of_nonneg_left h_step_38867 (h_step_37854 k hk)
      linarith
    have h_step_1557 : ∑ k ∈ s, B k ≤ n * (ξ * p) := by
      have h_step_14692 : m * θ ≤ θ / τ * p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h_step_31128]; nlinarith
      have : (n : ℝ) * m * w ≤ n * (θ / τ * p) := by
        calc (n : ℝ) * m * w ≤ n * m * θ := by gcongr
          _ = n * (m * θ) := by ring
          _ ≤ _ := by gcongr
      rw [h_step_39748]; nlinarith
    have hsum : ∑ k ∈ s, auxDef_596 (A k) (B k) ≤ n * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) := by
      calc ∑ k ∈ s, auxDef_596 (A k) (B k) ≤ ∑ k ∈ s, (A k * (2 * ξ) + B k * Real.log (1 / ξ)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * (2 * ξ) + (∑ k ∈ s, B k) * Real.log (1 / ξ) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact h_step_54013 _ (by positivity)
    have hφ : logDef_113 ξ = ξ * (1 + Real.log (1 / ξ)) := by
      unfold logDef_113; rw [one_div, Real.log_inv]; ring
    rw [hφ] at h_step_31833
    have e1 : (n : ℝ) * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) ≤ n * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) := by
      have : 0 ≤ (n : ℝ) * p * ξ * Real.log (1 / ξ) := by positivity
      nlinarith
    have e2 : (n : ℝ) * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) ≤ n * p * (ε / 256) :=
      mul_le_mul_of_nonneg_left h_step_31833 (by positivity)
    have aux_sym_7858 : 0 ≤ (n : ℝ) * p * (Real.log m - Real.log p) := by positivity
    have aux_sym_755 : 0 ≤ (n : ℝ) * (m * w) := by positivity
    have aux_sym_6595 : 0 ≤ ε / 256 := by positivity
    nlinarith [mul_nonneg aux_sym_6595 aux_sym_7858, mul_nonneg aux_sym_6595 aux_sym_755]

theorem sum_le_of_finset_card_lem_2 {ε θ : ℝ} (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1) (hθ : logDef_126 ε θ) (s : Finset ℤ) (n : ℕ)
    (hs : s.card = n) (A B C D : ℤ → ℝ) (p m w : ℝ) (h_step_37854 : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k)
    (aux_sym_9176 : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (h_step_35244 : ∀ k ∈ s, A k ≤ p) (h_step_48837 : ∀ k ∈ s, D k ≤ m)
    (hp0 : 0 ≤ p) (aux_sym_6094 : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p)
    (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, (auxDef_596 (A k) (B k) + auxDef_596 (C k) (D k)) ≤
      ε / 128 * n * (m * logDef_113 (p / m) + m * w) := by
  obtain ⟨h_step_54337, h_step_11842, h_step_13988, τ, h_step_31128, -, aux_sym_5417, hξ, h_step_31833⟩ := hθ
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases eq_or_lt_of_le hp0 with hp | hp
  · subst hp
    have hA : ∀ k ∈ s, A k = 0 := fun k hk => le_antisymm (h_step_35244 k hk) (h_step_37854 k hk)
    have hCs : ∑ k ∈ s, C k ≤ 0 := by simpa using hC
    have hC' : ∀ k ∈ s, C k = 0 := fun k hk =>
      le_antisymm ((Finset.single_le_sum aux_sym_9176 hk).trans hCs) (aux_sym_9176 k hk)
    have hz : ∑ k ∈ s, (auxDef_596 (A k) (B k) + auxDef_596 (C k) (D k)) = 0 :=
      sum_eq_zero fun k hk => by simp [hA k hk, hC' k hk, auxDef_596]
    rw [hz]
    have hm0 : 0 ≤ m := aux_sym_6094
    simp only [zero_div, logDef_113, zero_mul, sub_zero, mul_zero, zero_add]
    positivity
  · have hm : 0 < m := lt_of_lt_of_le hp aux_sym_6094
    have hCD := sum_le_of_finset_card_lem_5 s n hs C D aux_sym_9176 hD0 h_step_48837 h_step_54337 h_step_11842 hp aux_sym_6094 hC
    have hAB := sum_le_of_log_finset_lem s n hs A B h_step_37854 hB0 h_step_35244 hε aux_sym_3785 h_step_54337 h_step_11842 h_step_31128 aux_sym_5417 hξ h_step_31833 hp aux_sym_6094 hw0 hw hB
    rw [sum_add_distrib]
    have hM : p ≤ m * logDef_113 (p / m) := by
      have hφ2 : m * logDef_113 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
        unfold logDef_113
        rw [Real.log_div hp.ne' hm.ne']
        field_simp
        ring
      have hL2 : 0 ≤ Real.log m - Real.log p := by
        have := Real.log_le_log hp aux_sym_6094
        linarith
      rw [hφ2]
      nlinarith
    set M := m * logDef_113 (p / m)
    have h_step_40366 : 0 ≤ (n : ℝ) * M := mul_nonneg hN (hp.le.trans hM)
    have h1 := mul_le_mul_of_nonneg_right h_step_13988 h_step_40366
    have hmw : 0 ≤ (n : ℝ) * (m * w) := by positivity
    nlinarith [h1, h_step_40366, hmw]

end AuxNs3019.AuxNs6261.LogFinsetNs2
