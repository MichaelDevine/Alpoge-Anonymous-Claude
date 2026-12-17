module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Proofs.Topology.EventuallyFilterLogLe6

@[expose] public section

namespace aux_sym_10207.AuxNs404

open Real Filter

noncomputable def aux_decl_945 (h₀ x : ℝ) : ℝ := Real.log x / ⌈x ^ h₀ * Real.log x⌉₊

theorem eventually_filter_le_lem_87 {h₀ b : ℝ} (hh₀ : 0 < h₀) (hb : 0 < b) : ∀ᶠ x : ℝ in atTop,
    1 < x ∧ x ^ (-(h₀ + 1)) ≤ aux_decl_945 h₀ x ∧ aux_decl_945 h₀ x ≤ x ^ (-h₀) ∧ aux_decl_945 h₀ x ≤ b ∧
      1 ≤ ⌈x ^ h₀ * Real.log x⌉₊ ∧ (⌈x ^ h₀ * Real.log x⌉₊ : ℝ) ≤ x ^ (h₀ + 1) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_filter_le_lem_91 2 h₀ (h₀ + 1) 1 (by linarith),
    (tendsto_rpow_neg_atTop hh₀).eventually (gt_mem_nhds hb)] with x h1 hL h2 hb'
  have hx0 : 0 < x := by linarith
  have hxh : 1 ≤ x ^ h₀ := Real.one_le_rpow h1.le hh₀.le
  rw [pow_one] at h2
  have aux_sym_5024 : aux_decl_945 h₀ x = Real.log x / ⌈x ^ h₀ * Real.log x⌉₊ := rfl
  set L := Real.log x with h_step_47527
  set P := x ^ h₀ * L with hP
  have hP1 : 1 ≤ P := by rw [hP]; nlinarith
  have hn : P ≤ (⌈P⌉₊ : ℝ) := Nat.le_ceil P
  have hn' : (⌈P⌉₊ : ℝ) < P + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnpos : (0 : ℝ) < ⌈P⌉₊ := by linarith
  have aux_sym_10764 : (⌈P⌉₊ : ℝ) ≤ x ^ (h₀ + 1) := by linarith
  have hneg : x ^ (-h₀) = 1 / x ^ h₀ := by rw [Real.rpow_neg hx0.le, one_div]
  have hneg1 : x ^ (-(h₀ + 1)) = 1 / x ^ (h₀ + 1) := by rw [Real.rpow_neg hx0.le, one_div]
  have h_step_55469 : 0 < x ^ (h₀ + 1) := Real.rpow_pos_of_pos hx0 _
  have h_step_20849 : 0 < x ^ h₀ := Real.rpow_pos_of_pos hx0 _
  have h_step_14704 : 0 ≤ L := by linarith
  have hle : aux_decl_945 h₀ x ≤ x ^ (-h₀) := by
    rw [aux_sym_5024, hneg]
    calc L / (⌈P⌉₊ : ℝ) ≤ L / P := div_le_div_of_nonneg_left h_step_14704 (by linarith) hn
      _ = 1 / x ^ h₀ := by rw [hP]; field_simp
  refine ⟨h1, ?_, hle, le_trans hle hb'.le, Nat.one_le_ceil_iff.2 (by linarith), aux_sym_10764⟩
  rw [aux_sym_5024, hneg1]
  calc 1 / x ^ (h₀ + 1) ≤ L / x ^ (h₀ + 1) := div_le_div_of_nonneg_right hL h_step_55469.le
    _ ≤ L / (⌈P⌉₊ : ℝ) := div_le_div_of_nonneg_left h_step_14704 hnpos aux_sym_10764

theorem eventually_filter_le_lem_92 {d β a' h₀ aux_sym_2428 c : ℝ} (hβ : 0 < β) (hd : 0 ≤ d) (h_step_10688 : 0 ≤ aux_sym_2428)
    (hc : 3 * |a'| + 5 ≤ c) (hh₀ : 0 < h₀) : ∀ᶠ x : ℝ in atTop, ∀ N : ℝ, 2 * x ^ (|a'| + 1) ≤ N →
      N ≤ 4 * x ^ (|a'| + 1) + 4 →
      d * (Real.log x / β + 1) ≤ x ∧ d * (Real.log x / β + 1) ≤ N ∧
      d * (Real.log x / β + 1) * N ^ 2 * (1 + aux_sym_2428) * (2 * Real.log x * x ^ a' + 1) ≤
        x ^ (3 * |a'| + h₀ + 8) ∧
      d * (Real.log x / β + 1) * N ^ 2 * (1 + aux_sym_2428) * x ^ a' ≤ x ^ c ∧
      Real.log x / x + (1 + d * (Real.log x / β + 1) * aux_sym_2428) / Real.sqrt x ≤ 1 := by
  set a := |a'| with ha
  have ha0 : 0 ≤ a := abs_nonneg a'
  set D := d / β + d with hD
  have hD0 : 0 ≤ D := add_nonneg (div_nonneg hd hβ.le) hd
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_filter_le_lem_53 D 1 one_pos,
    eventually_filter_le_lem_91 (192 * D * (1 + aux_sym_2428)) (3 * a + 2) (3 * a + h₀ + 8) 2 (by linarith),
    eventually_filter_le_lem_91 (64 * D * (1 + aux_sym_2428)) (3 * a + 2) c 1 (by linarith),
    eventually_filter_le_lem_53 2 1 one_pos,
    eventually_filter_le_lem_53 (2 + 2 * D * aux_sym_2428) (1 / 2) (by norm_num)] with x h1 hL hM h3 h4 h5 aux_sym_10106
  intro N hN1 hN2
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_one] at hM h5
  simp only [pow_one] at h4
  set L := Real.log x with h_step_47527
  have h_step_14704 : 0 ≤ L := by linarith
  have h_step_35219 : d * (L / β + 1) ≤ D * L := by
    have e : d * (L / β + 1) = d / β * L + d := by ring
    rw [e, hD]; nlinarith [le_mul_of_one_le_right hd hL]
  have aux_sym_7333 : 0 ≤ d * (L / β + 1) := mul_nonneg hd (by have := div_nonneg h_step_14704 hβ.le; linarith)
  have hxa : 1 ≤ x ^ a := Real.one_le_rpow h1.le ha0
  have h_step_38481 : x ≤ x ^ (a + 1) := by
    have := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : (1 : ℝ) ≤ a + 1)
    rwa [Real.rpow_one] at this
  have h_step_23915 : N ≤ 8 * x ^ (a + 1) := by linarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_10870 : N ^ 2 ≤ 64 * (x ^ (a + 1) * x ^ (a + 1)) := by nlinarith
  have h_step_18079 : x ^ a' ≤ x ^ a := Real.rpow_le_rpow_of_exponent_le h1.le (le_abs_self a')
  have h_step_52514 : 0 ≤ x ^ a' := Real.rpow_nonneg hx0.le a'
  have aux_sym_5406 : x ^ (3 * a + 2) = x ^ (a + 1) * x ^ (a + 1) * x ^ a := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
  have hDL : 0 ≤ D * L := mul_nonneg hD0 h_step_14704
  have h_step_33655 : 0 ≤ 64 * (x ^ (a + 1) * x ^ (a + 1)) := by nlinarith
  have e1 : d * (L / β + 1) * N ^ 2 ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) :=
    mul_le_mul h_step_35219 h_step_10870 (sq_nonneg N) hDL
  have h_step_20236 : 0 ≤ 1 + aux_sym_2428 := by linarith
  have h_step_12408 : 0 ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + aux_sym_2428) :=
    mul_nonneg (mul_nonneg hDL h_step_33655) h_step_20236
  have e2 : d * (L / β + 1) * N ^ 2 * (1 + aux_sym_2428) ≤
      D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + aux_sym_2428) :=
    mul_le_mul_of_nonneg_right e1 h_step_20236
  have aux_sym_7858 : 2 * L * x ^ a' + 1 ≤ 3 * L * x ^ a := by
    nlinarith [mul_le_mul_of_nonneg_left h_step_18079 (by linarith : (0 : ℝ) ≤ 2 * L),
      mul_le_mul hL hxa zero_le_one h_step_14704]
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · calc d * (L / β + 1) * N ^ 2 * (1 + aux_sym_2428) * (2 * L * x ^ a' + 1)
        ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + aux_sym_2428) * (3 * L * x ^ a) :=
          mul_le_mul e2 aux_sym_7858 (by positivity) h_step_12408
      _ = 192 * D * (1 + aux_sym_2428) * (x ^ (3 * a + 2) * L ^ 2) := by rw [aux_sym_5406]; ring
      _ ≤ _ := h3
  · calc d * (L / β + 1) * N ^ 2 * (1 + aux_sym_2428) * x ^ a'
        ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + aux_sym_2428) * x ^ a :=
          mul_le_mul e2 h_step_18079 h_step_52514 h_step_12408
      _ = 64 * D * (1 + aux_sym_2428) * (x ^ (3 * a + 2) * L) := by rw [aux_sym_5406]; ring
      _ ≤ _ := h4
  · have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have hA : L / x ≤ 1 / 2 := by rw [div_le_iff₀ hx0]; linarith
    have h_step_366 : d * (L / β + 1) * aux_sym_2428 ≤ D * L * aux_sym_2428 := mul_le_mul_of_nonneg_right h_step_35219 h_step_10688
    have h_step_7549 : 0 ≤ D * aux_sym_2428 := mul_nonneg hD0 h_step_10688
    rw [← Real.sqrt_eq_rpow] at aux_sym_10106
    have hB : (1 + d * (L / β + 1) * aux_sym_2428) / Real.sqrt x ≤ 1 / 2 := by
      have e : (2 + 2 * D * aux_sym_2428) * L = 2 * L + 2 * (D * L * aux_sym_2428) := by ring
      rw [div_le_iff₀ hs]; linarith
    linarith

theorem aux_lem_22559 {A ε δ aux_sym_2428 K d c : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hδ : 0 < δ)
    (hc : |A| + 3 ≤ c) :
    ∀ᶠ x : ℝ in atTop,
      4 * Real.log x * (x ^ (-(A + 2)) + 1 / x ^ c) ≤ x ^ (-A) ∧
      K ≤ ε * Real.log x ∧ d * aux_sym_2428 * Real.log x ≤ δ / 2 * x ^ ε ∧ Real.log x ^ 2 ≤ x ^ ε ∧
      (⌈x ^ ε⌉₊ : ℝ) ≤ x ^ (0.9 : ℝ) ∧ 1 ≤ Real.log x := by
  have h_step_49763 : ε < (0.9 : ℝ) := by norm_num; linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (K / ε)),
    eventually_filter_le_lem_91 8 (-(A + 2)) (-A) 1 (by linarith),
    eventually_filter_le_lem_53 (2 * d * aux_sym_2428 / δ) ε hε,
    eventually_filter_le_lem_91 1 0 ε 2 hε,
    eventually_filter_le_lem_91 2 ε (0.9 : ℝ) 0 h_step_49763] with x h1 hL h_step_21241 hdc hsq h2
  have hx0 : 0 < x := by linarith
  have aux_sym_9303 : 1 ≤ Real.log x := le_trans (le_max_left _ _) hL
  have hLK : K / ε ≤ Real.log x := le_trans (le_max_right _ _) hL
  simp only [pow_one, pow_zero, mul_one, Real.rpow_zero, one_mul] at h_step_21241 hsq h2
  refine ⟨?_, ?_, ?_, hsq, ?_, aux_sym_9303⟩
  · have hc' : 1 / x ^ c ≤ x ^ (-(A + 2)) := by
      rw [one_div, ← Real.rpow_neg hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith [le_abs_self A])
    have h_step_14704 : 0 ≤ 4 * Real.log x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hc' h_step_14704]
  · calc K = ε * (K / ε) := by field_simp
      _ ≤ ε * Real.log x := by gcongr
  · have e : d * aux_sym_2428 * Real.log x = δ / 2 * (2 * d * aux_sym_2428 / δ * Real.log x) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hdc (by positivity)
  · have hxe : 1 ≤ x ^ ε := Real.one_le_rpow h1.le hε.le
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le ε)
    linarith

theorem eventually_filter_le_lem_12 {B d : ℝ} {c c' : ℕ} (hc : 3 ≤ c) (hd : 0 ≤ d) : ∀ᶠ x : ℝ in atTop,
    x ^ 2 ≤ Real.log ⌈Real.exp (x ^ 2)⌉₊ ∧ Real.log ⌈Real.exp (x ^ 2)⌉₊ ≤ 2 * x ^ 2 ∧
    d * Real.log ⌈Real.exp (x ^ 2)⌉₊ ≤ x ^ c ∧
    ∀ Y h : ℝ, Real.log Y ≤ B * Real.log x → 0 < h → h ≤ x ^ B →
      Y ^ ⌈x⌉₊ * (h * x ^ c) ^ c' ≤ ⌈Real.exp (x ^ 2)⌉₊ ∧
      10 * d * Y ^ ⌈x⌉₊ ≤ ((x ^ c) ^ (4 * c + 4))⁻¹ * ⌈Real.exp (x ^ 2)⌉₊ := by
  set K : ℝ := |B| + (c' : ℝ) * (|B| + (c : ℝ)) + 1 + ((4 * c + 4 : ℕ) : ℝ) * (c : ℝ) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  filter_upwards [eventually_ge_atTop (max 1 (10 * d)),
    eventually_filter_le_lem_53 (2 * |B| + 2 * K) 1 one_pos, eventually_ge_atTop (2 * d)]
    with x hx h_step_34892 h_step_14451
  have h1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have h_step_42554 : 10 * d ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_one] at h_step_34892
  have hxL : x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
  set L := Real.log x with h_step_47527
  have h_step_14704 : 0 ≤ L := Real.log_nonneg h1
  set E := Real.exp (x ^ 2) with hE
  set Q : ℝ := (⌈E⌉₊ : ℝ) with hQ
  have h_step_4984 : E ≤ Q := Nat.le_ceil E
  have h_step_852 : Q < E + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h_step_4308 : 0 < E := Real.exp_pos _
  have h_step_17208 : 0 < Q := by linarith
  have aux_sym_8976 : x ^ 2 ≤ Real.log Q := by
    have := Real.log_le_log h_step_4308 h_step_4984; rwa [hE, Real.log_exp] at this
  have aux_sym_2947 : 2 ≤ E := by
    have := Real.add_one_le_exp (x ^ 2); have : 1 ≤ x ^ 2 := one_le_pow₀ h1; linarith
  have aux_sym_10764 : Real.log Q ≤ 2 * x ^ 2 := by
    have h_step_21208 : Q ≤ Real.exp (2 * x ^ 2) := by
      rw [show 2 * x ^ 2 = x ^ 2 + x ^ 2 by ring, Real.exp_add, ← hE]
      have := mul_le_mul_of_nonneg_right aux_sym_2947 h_step_4308.le; linarith
    have := Real.log_le_log h_step_17208 h_step_21208; rwa [Real.log_exp] at this
  have hx3 : x ^ 3 ≤ x ^ c := pow_le_pow_right₀ h1 hc
  have hdl : d * Real.log Q ≤ x ^ c := by
    have := mul_le_mul_of_nonneg_left aux_sym_10764 hd
    have := mul_le_mul_of_nonneg_right h_step_14451 (sq_nonneg x)
    have e : x ^ 3 = x * x ^ 2 := by ring
    linarith
  refine ⟨aux_sym_8976, aux_sym_10764, hdl, ?_⟩
  intro Y h hY aux_sym_8602 h_step_37174
  have h_step_2513 : 0 ≤ |B| * L := mul_nonneg (abs_nonneg B) h_step_14704
  have h_step_32436 : |Y| ≤ Real.exp (|B| * L) := by
    rcases le_or_gt |Y| 1 with h_step_40752 | h_step_40752
    · exact le_trans h_step_40752 (Real.one_le_exp h_step_2513)
    · have hpos : 0 < |Y| := by linarith
      rw [← Real.exp_log hpos, Real.log_abs]
      exact Real.exp_le_exp.2 (le_trans hY (mul_le_mul_of_nonneg_right (le_abs_self B) h_step_14704))
  have hn1 : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
  have hA1 : Y ^ ⌈x⌉₊ ≤ Real.exp (|B| * L * (x + 1)) := by
    calc Y ^ ⌈x⌉₊ ≤ |Y ^ ⌈x⌉₊| := le_abs_self _
      _ = |Y| ^ ⌈x⌉₊ := abs_pow Y _
      _ ≤ Real.exp (|B| * L) ^ ⌈x⌉₊ := pow_le_pow_left₀ (abs_nonneg Y) h_step_32436 _
      _ = Real.exp ((⌈x⌉₊ : ℝ) * (|B| * L)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (|B| * L * (x + 1)) := by
        apply Real.exp_le_exp.2
        linarith [mul_le_mul_of_nonneg_right hn1 h_step_2513]
  have hxc : x ^ c = Real.exp ((c : ℝ) * L) := by
    rw [Real.exp_nat_mul, ← hxL]
  have hhx : h * x ^ c ≤ Real.exp ((|B| + (c : ℝ)) * L) := by
    have hh' : h ≤ Real.exp (|B| * L) := by
      calc h ≤ x ^ B := h_step_37174
        _ = Real.exp (L * B) := Real.rpow_def_of_pos hx0 B
        _ ≤ Real.exp (|B| * L) := Real.exp_le_exp.2
            (by linarith [mul_le_mul_of_nonneg_right (le_abs_self B) h_step_14704])
    rw [hxc, add_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le
  have h_step_15177 : (h * x ^ c) ^ c' ≤ Real.exp ((c' : ℝ) * ((|B| + (c : ℝ)) * L)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (mul_pos aux_sym_8602 (pow_pos hx0 c)).le hhx c'
  have aux_sym_8738 : (2 * |B| + 2 * K) * L = 2 * |B| * L + 2 * (K * L) := by ring
  have h_step_27164 : 2 * |B| * L ≤ x := by linarith [mul_nonneg hK0 h_step_14704]
  have hKL : 2 * K * L ≤ x := by linarith [mul_nonneg hK0 h_step_14704]
  have aux_sym_5369 : 2 * |B| * L * x ≤ x * x := mul_le_mul_of_nonneg_right h_step_27164 hx0.le
  have aux_sym_4354 : x ≤ x * x := by linarith [mul_le_mul_of_nonneg_left h1 hx0.le]
  have hc0 : (0 : ℝ) ≤ ((4 * c + 4 : ℕ) : ℝ) * (c : ℝ) := by positivity
  have h_step_51377 : (0 : ℝ) ≤ (c' : ℝ) * (|B| + (c : ℝ)) := by positivity
  have aux_sym_10825 : (|B| + (c' : ℝ) * (|B| + (c : ℝ))) * L ≤ K * L :=
    mul_le_mul_of_nonneg_right (by rw [hK]; linarith) h_step_14704
  have G2 : (1 + |B| + ((4 * c + 4 : ℕ) : ℝ) * (c : ℝ)) * L ≤ K * L :=
    mul_le_mul_of_nonneg_right (by rw [hK]; linarith) h_step_14704
  constructor
  · calc Y ^ ⌈x⌉₊ * (h * x ^ c) ^ c'
        ≤ Real.exp (|B| * L * (x + 1)) * Real.exp ((c' : ℝ) * ((|B| + (c : ℝ)) * L)) :=
          mul_le_mul hA1 h_step_15177 (pow_nonneg (mul_pos aux_sym_8602 (pow_pos hx0 c)).le c') (Real.exp_pos _).le
      _ = Real.exp (|B| * L * (x + 1) + (c' : ℝ) * ((|B| + (c : ℝ)) * L)) :=
          (Real.exp_add _ _).symm
      _ ≤ E := Real.exp_le_exp.2 (by linarith)
      _ ≤ Q := h_step_4984
  · have hX : 0 < (x ^ c) ^ (4 * c + 4) := pow_pos (pow_pos hx0 c) _
    rw [inv_mul_eq_div, le_div_iff₀ hX]
    have hXe : (x ^ c) ^ (4 * c + 4) = Real.exp (((4 * c + 4 : ℕ) : ℝ) * ((c : ℝ) * L)) := by
      rw [hxc, ← Real.exp_nat_mul]
    have h_step_42131 : 10 * d ≤ Real.exp L := by rw [← hxL]; exact h_step_42554
    have h_step_53363 : 10 * d * Y ^ ⌈x⌉₊ ≤ Real.exp L * Real.exp (|B| * L * (x + 1)) :=
      le_trans (mul_le_mul_of_nonneg_left hA1 (by linarith))
        (mul_le_mul_of_nonneg_right h_step_42131 (Real.exp_pos _).le)
    calc 10 * d * Y ^ ⌈x⌉₊ * (x ^ c) ^ (4 * c + 4)
        ≤ Real.exp L * Real.exp (|B| * L * (x + 1)) * (x ^ c) ^ (4 * c + 4) :=
          mul_le_mul_of_nonneg_right h_step_53363 hX.le
      _ = Real.exp (L + |B| * L * (x + 1) + ((4 * c + 4 : ℕ) : ℝ) * ((c : ℝ) * L)) := by
          rw [hXe, ← Real.exp_add, ← Real.exp_add]
      _ ≤ E := Real.exp_le_exp.2 (by linarith)
      _ ≤ Q := h_step_4984

end aux_sym_10207.AuxNs404
