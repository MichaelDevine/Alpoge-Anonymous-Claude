module

public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.General.ExpLogSqrt5
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxStruct21.AuxNs5961

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

theorem aux_lem_3972 {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {f : Λ → ℤ → ℕ} {e : ℕ → ℕ} {E ρ o ε lo U δ o' ε' U' δ' : ℝ} (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U)
    (hδ : δ ≤ δ') (hL : auxDef_14228 w sc h η m f e E ρ o ε lo U δ) : auxDef_14228 w sc h η m f e E ρ o' ε' lo U' δ' := by
  obtain ⟨S, hS⟩ := hL
  obtain ⟨S', hy⟩ := AuxStruct23.mono le_rfl le_rfl ho hε S
  refine ⟨S', ?_⟩
  rw [hy]
  exact of_nnreal_lem_6 hU hδ hS

theorem aux_lem_312 {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop, C * x ^ (-A) + x ^ (-(A / 3)) ≤ x ^ (-(A / 4)) := by
  have t1 := tendsto_rpow_neg_atTop (show 0 < A / 12 by positivity)
  have t2 := tendsto_rpow_neg_atTop (show 0 < 3 * A / 4 by positivity)
  filter_upwards [Filter.eventually_gt_atTop 0, t1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    t2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / (2 * (C + 1)) by positivity))] with x hx h1 h2
  have e1 : x ^ (-(A / 3)) = x ^ (-(A / 4)) * x ^ (-(A / 12)) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have e2 : x ^ (-A) = x ^ (-(A / 4)) * x ^ (-(3 * A / 4)) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hp : 0 < x ^ (-(A / 4)) := Real.rpow_pos_of_pos hx _
  have hq : 0 ≤ x ^ (-(3 * A / 4)) := Real.rpow_nonneg hx.le _
  have hk : (C + 1) * (1 / (2 * (C + 1))) = 1 / 2 := by field_simp
  have h2' : C * x ^ (-(3 * A / 4)) ≤ 1 / 2 := by
    have : C * x ^ (-(3 * A / 4)) ≤ (C + 1) * (1 / (2 * (C + 1))) :=
      mul_le_mul (by linarith) h2 hq (by linarith)
    linarith
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left h2' hp.le, mul_le_mul_of_nonneg_left h1 hp.le]

theorem aux_le_lem_1332 {n C C₃ C₃' : ℝ} (hn : 1 ≤ n) (hC : C ≤ n) (h : C₃' + 1 ≤ C₃) (aux_sym_9176 : 0 ≤ C) :
    C * n ^ (-C₃) ≤ n ^ (-C₃') := by
  have aux_sym_1930 : 0 < n := by linarith
  have h1 : n ^ (-C₃) ≤ n ^ (-(C₃' + 1)) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have h2 : n ^ (-(C₃' + 1)) = n ^ (-C₃') * n⁻¹ := by
    rw [show -(C₃' + 1) = -C₃' + (-1) by ring, Real.rpow_add aux_sym_1930, Real.rpow_neg_one]
  have h3 : C / n ≤ 1 := by rw [div_le_one aux_sym_1930]; exact hC
  have hp : 0 ≤ n ^ (-C₃') := Real.rpow_nonneg aux_sym_1930.le _
  calc C * n ^ (-C₃) ≤ C * (n ^ (-C₃') * n⁻¹) := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 aux_sym_9176
    _ = n ^ (-C₃') * (C / n) := by ring
    _ ≤ n ^ (-C₃') * 1 := mul_le_mul_of_nonneg_left h3 hp
    _ = n ^ (-C₃') := mul_one _

theorem log_le_lem_217 {n l : ℝ} (hn : 1 ≤ n) (hl : 2 ≤ l) :
    n * l ^ 3 / Real.log 2 ≤ (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) ∧
      (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) ≤ 2 * n * l ^ 3 / Real.log 2 ∧
      n * l ^ 3 ≤ (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) ∧ (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) ≤ 2 * n * l ^ 3 := by
  have aux_sym_7560 := Real.log_two_gt_d9
  have h_step_24669 := Real.log_two_lt_d9
  have hL : 0 < Real.log 2 := by linarith
  have h_step_27671 : (2 : ℝ) ^ 3 ≤ l ^ 3 := pow_le_pow_left₀ (by norm_num) hl 3
  have h_step_18568 : 8 ≤ n * l ^ 3 := by nlinarith
  have hyL : n * l ^ 3 / Real.log 2 * Real.log 2 = n * l ^ 3 := div_mul_cancel₀ _ hL.ne'
  have h_step_33559 : n * l ^ 3 ≤ n * l ^ 3 / Real.log 2 := by rw [le_div_iff₀ hL]; nlinarith
  have hc1 : n * l ^ 3 / Real.log 2 ≤ (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
  have aux_sym_514 : (⌈n * l ^ 3 / Real.log 2⌉₊ : ℝ) < n * l ^ 3 / Real.log 2 + 1 := Nat.ceil_lt_add_one (by linarith)
  have h_step_49017 : 2 * n * l ^ 3 / Real.log 2 = 2 * (n * l ^ 3 / Real.log 2) := by ring
  refine ⟨hc1, ?_, h_step_33559.trans hc1, ?_⟩
  · rw [h_step_49017]; linarith
  · have hm := mul_le_mul_of_nonneg_left (le_of_lt aux_sym_7560) (show 0 ≤ n * l ^ 3 / Real.log 2 by linarith)
    nlinarith

theorem aux_le_lem_3315 {cp : ℝ} {n m : ℕ} (hcp : 0 < cp) (hn : 1 ≤ n) (h_step_8928 : cp * n ≤ m) (hmn : m ≤ n)
    (h4 : 4 / cp ^ 2 ≤ n) : cp ^ 2 / 4 * n ≤ (⌊cp * m / 2⌋₊ : ℝ) ∧ (⌊cp * m / 2⌋₊ : ℝ) ≤ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h_step_28896 : cp ≤ 1 := by nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h0 : 0 ≤ cp * m / 2 := by positivity
  have h_step_6129 : 4 ≤ (n : ℝ) * cp ^ 2 := (div_le_iff₀ (by positivity)).1 h4
  constructor
  · have hf := Nat.sub_one_lt_floor (cp * m / 2)
    nlinarith [mul_le_mul_of_nonneg_left h_step_8928 hcp.le]
  · have := Nat.floor_le h0
    nlinarith [mul_le_mul_of_nonneg_right h_step_28896 hm0]

theorem card_le_lem_77 {m r N₁ n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {x a a' : ℝ} (hx : 2 ≤ x)
    (hΛ : (Fintype.card Λ : ℝ) ≤ x ^ a) (hN : (N₁ : ℝ) ≤ x ^ a') (hmn : m ≤ n) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.95 : ℝ)) :
    (Fintype.card (aux_sym_10207.AuxNs259.AuxNs5398 m r Λ × Fin N₁) : ℝ) ≤ x ^ (a + 2 + |a'|) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hK : Fintype.card (aux_sym_10207.AuxNs259.AuxNs5398 m r Λ) ≤ Fintype.card Λ * (m + 1) := by
    calc Fintype.card (aux_sym_10207.AuxNs259.AuxNs5398 m r Λ) ≤ Fintype.card (Λ × Fin (m + 1)) := Fintype.card_subtype_le _
      _ = Fintype.card Λ * (m + 1) := by simp
  have hK' : (Fintype.card (aux_sym_10207.AuxNs259.AuxNs5398 m r Λ) : ℝ) ≤ Fintype.card Λ * ((m : ℝ) + 1) := by
    exact_mod_cast hK
  have hm : (m : ℝ) + 1 ≤ x ^ (2 : ℝ) := by
    have h1 : x ^ (0.95 : ℝ) ≤ x := by
      calc x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [Real.rpow_two]; nlinarith
  have hN' : x ^ a' ≤ x ^ |a'| := Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self a')
  rw [Fintype.card_prod, Fintype.card_fin, Real.rpow_add hx0, Real.rpow_add hx0]
  push_cast
  apply mul_le_mul _ (hN.trans hN') (Nat.cast_nonneg _) (by positivity)
  exact hK'.trans (mul_le_mul hΛ hm (by positivity) (by positivity))

theorem eventually_filter_le_lem_41 {xA h_step_35227 C ϑ cp β₀ cr h₀ A₁ : ℝ} (aux_sym_4395 : 0 < ϑ) (hh₀ : 0 < h₀) (hA₁ : 0 < A₁) (hC : 0 ≤ C)
    (hβ₀ : 0 < β₀) :
    ∀ᶠ x : ℝ in Filter.atTop, xA ≤ x ∧ h_step_35227 ≤ x ∧ 2 ≤ x ∧ 2 * C + 2 ≤ Real.log x ∧ 4 / cp ^ 2 ≤ x ^ ϑ ∧
      10 ^ 6 / β₀ / cr ≤ x ^ ϑ ∧ C ≤ x ^ ϑ ∧ x ^ (-h₀) ≤ β₀ ^ 2 / 10 ^ 6 ∧
      C * x ^ (-A₁) + x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) := by
  have hr : Filter.Tendsto (fun x : ℝ => x ^ ϑ) Filter.atTop Filter.atTop := tendsto_rpow_atTop aux_sym_4395
  filter_upwards [Filter.eventually_ge_atTop xA, Filter.eventually_ge_atTop h_step_35227, Filter.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * C + 2), hr.eventually_ge_atTop (4 / cp ^ 2),
    hr.eventually_ge_atTop (10 ^ 6 / β₀ / cr), hr.eventually_ge_atTop C,
    (tendsto_rpow_neg_atTop hh₀).eventually (ge_mem_nhds (show (0 : ℝ) < β₀ ^ 2 / 10 ^ 6 by positivity)),
    aux_lem_312 hA₁ hC] with x h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256
  exact ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256⟩

end aux_sym_10207.AuxNs200.AuxStruct21.AuxNs5961
