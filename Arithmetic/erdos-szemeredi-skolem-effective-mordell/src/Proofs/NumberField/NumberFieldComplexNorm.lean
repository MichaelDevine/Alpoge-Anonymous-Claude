module
public import Proofs.NumberField.NumberFieldFinrankLinIndep2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

theorem aux_lem_3509 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : auxDef_3766 A) (hF : numberFieldLinIndepRingHomDef)
    (h_step_25942 : numberFieldFinrankRingHomDef_12) (h_step_26368 : numberFieldFinrankLinIndepDef_6) (hR : numberFieldFinrankLinIndepDef_4) (hB : numberFieldDef_204) : auxDef_6362 (auxDef_7920 A) := by
  intro n d t F _ _ hd σ α hind q hq
  obtain ⟨hα0, h_step_3691⟩ := hB.1 F n α
  have h_step_23650 : 1 ≤ logDef_125 α := by linarith
  have aux_sym_1386 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have h_step_27044 : (0 : ℝ) < |(q : ℝ)| := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have h_step_11712 : ∀ i, 0 ≤ auxDef_2491 ((q : ℝ) * σ (α i)) := fun i => abs_nonneg _
  have h_step_1915 : 0 ≤ ∏ i, auxDef_2491 ((q : ℝ) * σ (α i)) := Finset.prod_nonneg fun i _ => h_step_11712 i
  have h_step_15364 : 1 ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) := Real.one_le_rpow aux_sym_1386 (by positivity)
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_17208 : (0 : ℝ) ≤ A (n + 1) (n + 1) d (2 * t + 1) := Nat.cast_nonneg _
  have hcast : (auxDef_7920 A n d t : ℝ) = (1 + d) + n * d * (3 + d + (((n : ℝ) + 1) +
      A (n + 1) (n + 1) d (2 * t + 1) + d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1)))) := by
    simp only [auxDef_7920]; push_cast; ring
  rw [hcast]
  set h_step_18045 : ℝ := (A (n + 1) (n + 1) d (2 * t + 1) : ℝ) with h_step_37700
  set aux_sym_7990 : ℝ := ((n : ℝ) + 1) + h_step_18045 + d * (n + 2 + h_step_18045) with hBc
  have h_step_45533 : 0 ≤ aux_sym_7990 := by positivity
  set c : ℝ := (d : ℝ) * (3 + d + aux_sym_7990) with hc
  have hc0 : 0 ≤ c := by positivity
  by_cases hP : Real.exp (-((1 + (d : ℝ)) * logDef_125 α)) ≤
      |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, auxDef_2491 ((q : ℝ) * σ (α i))
  · refine le_trans (Real.exp_le_exp.mpr ?_) hP
    have : 0 ≤ (n : ℝ) * c * logDef_125 α := by positivity
    linarith
  push_neg at hP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hP
    have : Real.exp (-((1 + (d : ℝ)) * logDef_125 α)) ≤ 1 := by
      have : 0 ≤ (1 + (d : ℝ)) * logDef_125 α := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    linarith
  obtain ⟨aux_sym_8385, h_step_12416, aux_sym_8200⟩ := hF F n α σ q
  have aux_sym_903 := h_step_25942 F n α σ q hq
  rw [hd] at aux_sym_903
  set x := ringHomDef_106 σ α q with h_step_5469
  have hx0 : x 0 = q := by simp [h_step_5469, ringHomDef_106]
  have h_step_16173 : x ≠ 0 := fun h => hq (by rw [← hx0, h]; rfl)
  have h_step_53042 : 1 ≤ aux_sym_7327 x := hB.2 _ x h_step_16173
  have h_step_14307 : |(q : ℝ)| ≤ aux_sym_7327 x := by
    have := le_ciSup (Set.finite_range fun i => |((x i : ℤ) : ℝ)|).bddAbove 0
    simpa [aux_sym_7327, hx0] using this
  set E : ℝ := 2 * Real.exp ((d : ℝ) * aux_sym_9179 α) with hE
  have aux_sym_4735 : 1 ≤ E := by
    have : 1 ≤ Real.exp ((d : ℝ) * aux_sym_9179 α) := Real.one_le_exp (by positivity)
    linarith
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h_step_7720 : Real.log E ≤ (1 + d) * logDef_125 α := by
    rw [hE, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have : (d : ℝ) * aux_sym_9179 α ≤ d * logDef_125 α := mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653
    linarith
  have h_step_9618 : 0 ≤ Real.log E := Real.log_nonneg aux_sym_4735
  set e2 : ℝ := 1 / (((2 * t + 1 : ℕ) : ℝ) + 1) with aux_sym_5187
  have h_step_48250 : e2 = (1 / ((t : ℝ) + 1)) / 2 := by rw [aux_sym_5187]; push_cast; field_simp; ring
  have h_step_50953 : 0 ≤ e2 := by positivity
  have h_step_36498 : |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, auxDef_2491 ((q : ℝ) * σ (α i)) ≤ E ^ (-e2) := by
    refine hP.le.trans ?_
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have : Real.log E * e2 ≤ Real.log E := by
      have : e2 ≤ 1 := by rw [h_step_48250]; linarith
      exact mul_le_of_le_one_right h_step_9618 this
    have h3 : Real.log E * (-e2) = -(Real.log E * e2) := by ring
    rw [h3]; linarith
  have h_step_46615 : ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (auxDef_6441 α (id i) j) *
      (x j : ℂ)‖ ≤ aux_sym_7327 x ^ (-e2) := by
    rw [aux_sym_8200]
    have hsplit : |(q : ℝ)| * ∏ i, auxDef_2491 ((q : ℝ) * σ (α i)) =
        |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, auxDef_2491 ((q : ℝ) * σ (α i))) := by
      rw [← mul_assoc, ← Real.rpow_add h_step_27044]; simp
    rw [hsplit]
    have h_step_37784 : (E * |(q : ℝ)|) ^ (-e2) = E ^ (-e2) * |(q : ℝ)| ^ (-e2) :=
      Real.mul_rpow (by linarith) (by linarith)
    calc |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, auxDef_2491 ((q : ℝ) * σ (α i)))
        ≤ |(q : ℝ)| ^ (-e2) * E ^ (-e2) := by
          apply mul_le_mul _ h_step_36498 (by positivity) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le aux_sym_1386 (by rw [h_step_48250]; linarith)
      _ = (E * |(q : ℝ)|) ^ (-e2) := by rw [h_step_37784]; ring
      _ ≤ aux_sym_7327 x ^ (-e2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) aux_sym_903 (by linarith)
  have h_step_7959 : Real.log |(q : ℝ)| ≤ aux_sym_7990 * logDef_125 α := by
    have h_step_23243 : Real.log |(q : ℝ)| ≤ Real.log (aux_sym_7327 x) := Real.log_le_log h_step_27044 h_step_14307
    have h_step_14648 : h_step_18045 * aux_sym_7731 (auxDef_6441 α) ≤ h_step_18045 * logDef_125 α := mul_le_mul_of_nonneg_left h_step_12416 h_step_17208
    by_cases h_step_34892 : h_step_18045 * aux_sym_7731 (auxDef_6441 α) < Real.log (aux_sym_7327 x)
    · obtain ⟨y, hy0, hyx, h_step_44593⟩ :=
        hQ (n + 1) (n + 1) d (2 * t + 1) (by omega) F hd (Complex.ofRealHom.comp σ) (auxDef_6441 α) id
          aux_sym_8385 x h_step_16173 h_step_46615 h_step_34892
      have hrel := hR F n α σ hind q hq y hy0 hyx
      rw [hd] at hrel
      have hy1 : 1 ≤ aux_sym_7327 y := hB.2 _ y hy0
      have hln : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h_step_30762 : Real.log (((n : ℝ) + 1) * aux_sym_7327 y) = Real.log ((n : ℝ) + 1) + Real.log (aux_sym_7327 y) :=
        Real.log_mul (by positivity) (by linarith)
      rw [h_step_30762] at hrel
      have h_step_25394 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * logDef_125 α := le_mul_of_one_le_right (by positivity) h_step_23650
      have hyh : Real.log (aux_sym_7327 y) ≤ h_step_18045 * logDef_125 α := h_step_44593.trans h_step_14648
      have hinner : aux_sym_9179 α + (Real.log ((n : ℝ) + 1) + Real.log (aux_sym_7327 y)) ≤
          (n + 2 + h_step_18045) * logDef_125 α := by linarith
      have := mul_le_mul_of_nonneg_left hinner aux_sym_6653
      rw [hBc]; linarith
    · push_neg at h_step_34892
      have h_step_49406 : 0 ≤ (d : ℝ) * (n + 2 + h_step_18045) := by positivity
      have h_step_16276 : h_step_18045 ≤ aux_sym_7990 := by rw [hBc]; linarith
      have : h_step_18045 * logDef_125 α ≤ aux_sym_7990 * logDef_125 α := mul_le_mul_of_nonneg_right h_step_16276 (by linarith)
      linarith
  have hfac : ∀ i, Real.exp (-(c * logDef_125 α)) ≤ auxDef_2491 ((q : ℝ) * σ (α i)) := by
    intro i
    have hl := h_step_26368 F n α σ hind q hq i
    rw [hd] at hl
    refine le_trans (Real.exp_le_exp.mpr ?_) hl
    have h_step_53569 : Real.log (2 * aux_sym_7327 x) ≤ Real.log 2 + Real.log E + Real.log |(q : ℝ)| := by
      rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) (by linarith)
    have aux_sym_7472 : aux_sym_9179 α + Real.log (2 * aux_sym_7327 x) ≤ (3 + d + aux_sym_7990) * logDef_125 α := by linarith
    have := mul_le_mul_of_nonneg_left aux_sym_7472 aux_sym_6653
    rw [hc]; linarith
  have h_step_25594 : Real.exp (-((n : ℝ) * c * logDef_125 α)) ≤ ∏ i, auxDef_2491 ((q : ℝ) * σ (α i)) := by
    calc Real.exp (-((n : ℝ) * c * logDef_125 α)) = ∏ _i : Fin n, Real.exp (-(c * logDef_125 α)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, Real.exp_eq_exp]
          ring
      _ ≤ ∏ i, auxDef_2491 ((q : ℝ) * σ (α i)) := by
          gcongr with i
          exact hfac i
  have h_step_26588 : Real.exp (-(((1 + (d : ℝ)) + n * c) * logDef_125 α)) ≤ Real.exp (-((n : ℝ) * c * logDef_125 α)) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (1 + (d : ℝ)) * logDef_125 α := by positivity
    linarith
  calc Real.exp (-(((1 + (d : ℝ)) + n * d * (3 + d + aux_sym_7990)) * logDef_125 α))
      = Real.exp (-(((1 + (d : ℝ)) + n * c) * logDef_125 α)) := by rw [hc, Real.exp_eq_exp]; ring
    _ ≤ ∏ i, auxDef_2491 ((q : ℝ) * σ (α i)) := h_step_26588.trans h_step_25594
    _ ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, auxDef_2491 ((q : ℝ) * σ (α i)) :=
        le_mul_of_one_le_left h_step_1915 h_step_15364

end aux_sym_5167.AuxNs191.AuxNs380
