module
public import Proofs.Derivation.DerivationMvpolyMatrixEq49
public import Proofs.MvPolynomial.MvpolyPolyFinsetLe7

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
namespace AuxNs3094
open MvPolynomial

theorem aux_le_lem_2029 (M : ℝ) (n : ℕ) (hM : 1 ≤ M) (hn : 1 ≤ n) :
    1 ≤ M ^ (1 / (48 * n : ℝ)) ∧ M ^ (1 / (48 * n : ℝ)) ≤ (M ^ (1 / (48 * n : ℝ))) ^ n ∧
      M = ((M ^ (1 / (48 * n : ℝ))) ^ n) ^ 48 ∧
      ∀ j : ℕ, (M ^ j) ^ (1 / (48 * n : ℝ)) = (M ^ (1 / (48 * n : ℝ))) ^ j := by
  have aux_sym_7333 : 0 ≤ M := by linarith
  have aux_sym_1930 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 1 ≤ M ^ (1 / (48 * n : ℝ)) := Real.one_le_rpow hM (by positivity)
  refine ⟨hr, ?_, ?_, fun j => ?_⟩
  · calc M ^ (1 / (48 * n : ℝ)) = (M ^ (1 / (48 * n : ℝ))) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hr hn
  · rw [← pow_mul, ← Real.rpow_natCast (M ^ _) (n * 48), ← Real.rpow_mul aux_sym_7333]
    have h : (1 / (48 * n : ℝ)) * ((n * 48 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [h, Real.rpow_one]
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_7333, ← Real.rpow_mul aux_sym_7333,
      mul_comm]

theorem aux_le_lem_360 (a κ B : ℝ) (z : ℤ × ℤ) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1 / 4) (hB : 1 ≤ B)
    (h1 : B ≤ (z.2 : ℝ)) (h2 : (z.2 : ℝ) ≤ 2 * B) (h3 : |(z.1 : ℝ) - a * z.2| ≤ κ * z.2) :
    aux_decl_53 z ≤ (2 * |a| + 4) * B := by
  have aux_sym_6589 : 0 ≤ (z.2 : ℝ) := by linarith
  have hu : |(z.1 : ℝ)| ≤ |(z.1 : ℝ) - a * z.2| + |a| * z.2 := by
    calc |(z.1 : ℝ)| = |((z.1 : ℝ) - a * z.2) + a * z.2| := by ring_nf
      _ ≤ |(z.1 : ℝ) - a * z.2| + |a * z.2| := abs_add_le _ _
      _ = |(z.1 : ℝ) - a * z.2| + |a| * z.2 := by rw [abs_mul, abs_of_nonneg aux_sym_6589]
  have ha : 0 ≤ |a| := abs_nonneg a
  unfold aux_decl_53
  rw [abs_of_nonneg aux_sym_6589]
  nlinarith

theorem aux_eq_lem_6894 (g h : aux_sym_3199) (z : ℤ × ℤ) : val (g * h) z = val g z * val h z := by
  simp [val, ev]

theorem aux_iff_lem_628 (a κ c : ℝ) (z : ℤ × ℤ) :
    ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_6577 1 a κ c ↔
      |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧ c < (z.2 : ℝ) := by
  simp [auxDef_6577]

end AuxNs3094

open AuxNs3094 in
theorem aux_sym_3796 : auxDef_12629 := by
  intro h_step_39245 h_step_50456 h_step_8482 h_step_15592 h_step_25942 f k a b ha aux_sym_8921 hk h_step_53513
  obtain ⟨F, a', b', aux_sym_5150, hF, hsupp, htop, -⟩ := id h_step_53513
  set n : ℕ := (4 * k + 2) * k with hn
  have hn1 : 1 ≤ n := by rw [hn]; nlinarith
  set ε : ℝ := 1 / (48 * n : ℝ) with h_step_37050
  have hε : 0 < ε := by positivity
  obtain ⟨H₁, C₁, hH₁, hC₁, hchain⟩ := h_step_39245 f ε hε
  obtain ⟨H₂, h_step_24853, hH₂, aux_sym_6518, c₀, h_step_30784, hc₀, hsize⟩ := h_step_15592 f k a b ε hk hε h_step_53513
  have hd : 0 < |a' - a| := abs_pos.mpr (sub_ne_zero.mpr aux_sym_5150)
  set κ : ℝ := min aux_sym_6518 (min (1 / 4) (|a' - a| / 4)) with h_step_34691
  have hκ : 0 < κ := lt_min h_step_30784 (lt_min (by norm_num) (by positivity))
  have h_step_24379 : κ ≤ aux_sym_6518 := min_le_left _ _
  have hκ₁ : κ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h_step_53948 : κ ≤ |a' - a| / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  set c : ℝ := max c₀ 1 with h_step_12036
  set aux_sym_8737 : ℝ := max h_step_24853 1 with h_step_20103
  have h_step_20480 : 1 ≤ aux_sym_8737 := le_max_right _ _
  set A₀ : ℝ := (|a'| + 1) / |a' - a| * C₁ with hA₀
  have h_step_50210 : 0 ≤ A₀ := by positivity
  set c₂ : ℝ := 2 * |a| + 4 with hc₂
  have h_step_31627 : 0 < c₂ := by positivity
  set D₀ : ℝ := (c₂ * aux_sym_8737) ^ ε with h_step_19176
  have h_step_15274 : 0 ≤ D₀ := by positivity
  set Γ : ℝ := (A₀ * c₂ * D₀) ^ (k - 2) with hΓ
  obtain ⟨aux_sym_2428, h_step_40890⟩ := aux_decl_297 F k a b a' b' κ aux_sym_8737 Γ hk ha aux_sym_8921 aux_sym_5150 hκ hκ₁ h_step_53948 hsupp htop h_step_25942 h_step_8482
  have hsub : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_6577 1 a κ c →
      ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_6577 1 a aux_sym_6518 c₀ := by
    intro z hz
    rw [aux_iff_lem_628] at hz ⊢
    have aux_sym_6589 : 0 ≤ (z.2 : ℝ) := by linarith [le_max_right c₀ 1, hz.2]
    exact ⟨le_trans hz.1 (mul_le_mul_of_nonneg_right h_step_24379 aux_sym_6589),
      lt_of_le_of_lt (le_max_left _ _) hz.2⟩
  refine ⟨κ, c, hκ, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  refine h_step_50456 f (H₁ * H₂) (auxDef_6577 1 a κ c) (1 / 8) (max aux_sym_8737 (2 * max aux_sym_2428 0)) ((4 * k + 2 : ℕ) : ℝ)
    (mul_ne_zero hH₁ hH₂) (by norm_num) ?_ ?_ ?_
  · rintro ⟨p, q⟩ hz
    have h : c < (q : ℝ) := hz.2
    have h1 : (1 : ℝ) ≤ q := by linarith [le_max_right c₀ 1]
    exact_mod_cast h1
  · intro z hz hH
    rw [aux_eq_lem_6894] at hH
    have h := (hsize z (hsub z hz) (right_ne_zero_of_mul hH)).1
    rw [Real.rpow_natCast]
    have h0 : 0 ≤ (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := by positivity
    calc (z.2 : ℝ) ≤ h_step_24853 * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := h
      _ ≤ max aux_sym_8737 (2 * max aux_sym_2428 0) * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) h0
  · intro N B hN hB T hT
    have hM : 1 ≤ 2 * N := by linarith
    obtain ⟨hr, h_step_52497, h_step_54427, aux_sym_5406⟩ := aux_le_lem_2029 (2 * N) n hM hn1
    set r : ℝ := (2 * N) ^ (1 / (48 * n : ℝ)) with h_step_7004
    set y : ℝ := r ^ n with h_step_54288
    have hy : 1 ≤ y := le_trans hr h_step_52497
    have hy0 : 0 ≤ y := by linarith
    have aux_sym_6804 : 0 ≤ N := by linarith
    have h_step_14040 := h_step_40890 y B T hy hB ?_
    · have h_step_45695 : y ^ 42 ≤ 2 * N ^ (7 / 8 : ℝ) := by
        have e1 : y ^ 42 = (2 * N) ^ (7 / 8 : ℝ) := by
          rw [h_step_54427, ← Real.rpow_natCast y 48, ← Real.rpow_mul hy0, ← Real.rpow_natCast y 42]
          norm_num
        have e2 : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        rw [e1, Real.mul_rpow (by norm_num) aux_sym_6804]
        exact mul_le_mul_of_nonneg_right e2 (by positivity)
      have h_step_10688 : aux_sym_2428 * y ^ 42 ≤ max aux_sym_2428 0 * y ^ 42 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h_step_6659 : 0 ≤ N ^ (7 / 8 : ℝ) := by positivity
      rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num]
      have hm : 0 ≤ max aux_sym_2428 0 := le_max_right _ _
      nlinarith [le_max_right aux_sym_8737 (2 * max aux_sym_2428 0), mul_le_mul_of_nonneg_left h_step_45695 hm]
    · intro z hz
      obtain ⟨h_step_3067, hH, hfN, h1, h2⟩ := hT z hz
      rw [aux_eq_lem_6894] at hH
      have h_step_6656 := left_ne_zero_of_mul hH
      have h_step_43708 := right_ne_zero_of_mul hH
      have ht := (aux_iff_lem_628 a κ c z).1 h_step_3067
      obtain ⟨aux_sym_4750, hss⟩ := hsize z (hsub z h_step_3067) h_step_43708
      have aux_sym_8343 : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
      have hf1 : 1 + |(val f z : ℝ)| ≤ 2 * N := by linarith
      refine ⟨h1, h2, ht.1, ?_, ?_⟩
      · calc |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ h_step_24853 * (1 + |(val f z : ℝ)|) ^ (1 + ε) := hss
          _ ≤ aux_sym_8737 * (2 * N) ^ (1 + ε) :=
            mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) hf1 (by positivity))
              (by positivity) (by positivity)
          _ = aux_sym_8737 * (2 * N * r) := by rw [Real.rpow_add (by positivity), Real.rpow_one]
          _ ≤ aux_sym_8737 * y ^ 49 := by
            rw [pow_succ, ← h_step_54427]
            gcongr
      · have aux_sym_2511 := le_of_mvpoly_lem_55 f F a b a' b' aux_sym_5150 hF C₁ ε (by linarith) z (hchain z h_step_6656) (k - 2)
        have aux_sym_2965 := aux_le_lem_360 a κ B z hκ.le hκ₁ hB h1 h2 ht.1
        have h_step_45645 : 0 < aux_decl_53 z := by unfold aux_decl_53; positivity
        have hBC : B ≤ aux_sym_8737 * (2 * N) ^ (4 * k + 2) :=
          calc B ≤ (z.2 : ℝ) := h1
            _ ≤ h_step_24853 * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := aux_sym_4750
            _ ≤ aux_sym_8737 * (2 * N) ^ (4 * k + 2) :=
              mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hf1 _)
                (by positivity) (by positivity)
        have h_step_28211 : c₂ * B ≤ c₂ * aux_sym_8737 * (2 * N) ^ (4 * k + 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hBC h_step_31627.le
        have h_step_2152 : aux_decl_53 z ^ ε ≤ D₀ * r ^ (4 * k + 2) := by
          calc aux_decl_53 z ^ ε ≤ (c₂ * aux_sym_8737 * (2 * N) ^ (4 * k + 2)) ^ ε :=
                Real.rpow_le_rpow h_step_45645.le (aux_sym_2965.trans h_step_28211) hε.le
            _ = D₀ * r ^ (4 * k + 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity), aux_sym_5406]
        have h_step_25411 : aux_decl_53 z ^ (1 + ε) ≤ c₂ * B * (D₀ * r ^ (4 * k + 2)) := by
          rw [Real.rpow_add h_step_45645, Real.rpow_one]
          exact mul_le_mul aux_sym_2965 h_step_2152 (by positivity) (by positivity)
        have aux_sym_11025 : (4 * k + 2) * (k - 2) ≤ n := by
          rw [hn]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hrk : r ^ ((4 * k + 2) * (k - 2)) ≤ y := pow_le_pow_right₀ hr aux_sym_11025
        have h_step_38570 : 0 ≤ aux_decl_53 z ^ (1 + ε) := by positivity
        calc |MvPolynomial.eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b']
              ((MvPolynomial.pderiv 0)^[k - 2] F)|
            ≤ (A₀ * aux_decl_53 z ^ (1 + ε)) ^ (k - 2) * |(val f z : ℝ)| := aux_sym_2511
          _ ≤ (A₀ * (c₂ * B * (D₀ * r ^ (4 * k + 2)))) ^ (k - 2) * (2 * N) := by
            gcongr
            linarith
          _ = (A₀ * c₂ * D₀ * B * r ^ (4 * k + 2)) ^ (k - 2) * (2 * N) := by ring
          _ = Γ * B ^ (k - 2) * r ^ ((4 * k + 2) * (k - 2)) * (2 * N) := by
            rw [hΓ, pow_mul, mul_pow, mul_pow]
          _ ≤ Γ * B ^ (k - 2) * y * y ^ 48 := by
            rw [← h_step_54427]
            gcongr
          _ = Γ * B ^ (k - 2) * y ^ 49 := by ring

end aux_sym_5167.AuxNs288.AuxNs4518
