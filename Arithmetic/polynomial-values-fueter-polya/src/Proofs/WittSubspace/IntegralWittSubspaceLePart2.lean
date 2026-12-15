module
public import Proofs.WittSubspace.IntegralDefsArtinGaloisMem

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves
private lemma witt_subspace_le_of_fin_place_lem_104 (w : FinitePlace ℚ) (z : ℤ) : w (z : ℚ) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun a b => FinitePlace.add_le w a b)

private lemma witt_subspace_le_of_fin_place_lem_80 (w : FinitePlace ℚ) {h_step_hyp_21518 h_step_hyp_27172 R : ℤ}
    (log_height_le_lem_26 : ∀ q : ℤ, q ∣ h_step_hyp_21518 → q ∣ h_step_hyp_27172 → q ∣ R) : w (R : ℚ) ≤ max (w (h_step_hyp_21518 : ℚ)) (w (h_step_hyp_27172 : ℚ)) := by
  obtain ⟨k, hk⟩ := log_height_le_lem_26 _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
  have hb : ((Int.gcd h_step_hyp_21518 h_step_hyp_27172 : ℤ) : ℚ) = h_step_hyp_21518 * h_step_hyp_21518.gcdA h_step_hyp_27172 + h_step_hyp_27172 * h_step_hyp_21518.gcdB h_step_hyp_27172 := by
    exact_mod_cast Int.gcd_eq_gcd_ab h_step_hyp_21518 h_step_hyp_27172
  calc w (R : ℚ) = w ((Int.gcd h_step_hyp_21518 h_step_hyp_27172 : ℤ) : ℚ) * w (k : ℚ) := by rw [hk, Int.cast_mul, map_mul]
    _ ≤ w ((Int.gcd h_step_hyp_21518 h_step_hyp_27172 : ℤ) : ℚ) * 1 :=
      mul_le_mul_of_nonneg_left (witt_subspace_le_of_fin_place_lem_104 w k) (apply_nonneg                 w _)
    _ = w ((h_step_hyp_21518 : ℚ) * h_step_hyp_21518.gcdA h_step_hyp_27172 + h_step_hyp_27172 * h_step_hyp_21518.gcdB h_step_hyp_27172) := by rw [mul_one, hb]
    _ ≤ max (w ((h_step_hyp_21518 : ℚ) * h_step_hyp_21518.gcdA h_step_hyp_27172)) (w ((h_step_hyp_27172 : ℚ) * h_step_hyp_21518.gcdB h_step_hyp_27172)) := FinitePlace.add_le w _ _
    _ ≤ max (w (h_step_hyp_21518 : ℚ)) (w (h_step_hyp_27172 : ℚ)) := by
      rw [map_mul, map_mul]
      exact max_le_max (mul_le_of_le_one_right (apply_nonneg w _)           (witt_subspace_le_of_fin_place_lem_104 w _))
        (mul_le_of_le_one_right (apply_nonneg w _) (witt_subspace_le_of_fin_place_lem_104                 w _))

private lemma witt_subspace_eq_of_fin_place_lem_82 (w : FinitePlace ℚ) {a b : ℤ} (h : w ((a : ℚ) * b) = 1) :
    w (a : ℚ) = 1 ∧ w (b : ℚ) = 1 := by
  rw [map_mul] at h
  have ha := witt_subspace_le_of_fin_place_lem_104 w a
  have hb := witt_subspace_le_of_fin_place_lem_104 w b
  have ha0 := apply_nonneg w (a : ℚ)
  have polynomial_rings_eq_lem_496 := apply_nonneg w (b : ℚ)
  exact ⟨le_antisymm ha (by nlinarith), le_antisymm hb (by nlinarith)⟩

private lemma witt_subspace_eq_of_fin_place_lem_32 (w : FinitePlace ℚ) {a : ℤ} (h : w (a : ℚ) ≠ 1) : w ((a : ℚ) + 1) = 1 := by
  have hna : IsNonarchimedean (w : ℚ → ℝ) := fun u v => FinitePlace.add_le w u v
  have hlt : w (a : ℚ) < w 1 := by rw [map_one]; exact lt_of_le_of_ne (witt_subspace_le_of_fin_place_lem_104 w a) h
  rw [hna.add_eq_right_of_lt (map_neg_eq_map w) hlt, map_one]

private lemma witt_subspace_exists_of_fin_place_lem_6 (w : FinitePlace ℚ) {x y h_step_hyp_21518 h_step_hyp_27172 c R : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (h_deriv_eq_hyp_12 : x * h_step_hyp_21518 + y * h_step_hyp_27172 = c) (log_height_le_lem_26 : ∀ q : ℤ, q ∣ h_step_hyp_21518 → q ∣ h_step_hyp_27172 → q ∣ R) :
    ∃ i : Fin 4, ![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] i ≠ 0 ∧
      (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      Real.log (w (R : ℚ)) ≤ Real.log (w (![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] i)) := by
  suffices h : ∃ i : Fin 4, (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      w (R : ℚ) ≤ w (![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] i) by
    obtain ⟨i, hu, hle⟩ := h
    have h_weighted_homog_hyp_12 : 0 < w (R : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hR)
    exact ⟨i, FinitePlace.pos_iff.1 (h_weighted_homog_hyp_12.trans_le hle), hu, Real.log_le_log h_weighted_homog_hyp_12 hle⟩
  have hxw : 0 < w (x : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hx)
  have hyw : 0 < w (y : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hy)
  have hx1 := witt_subspace_le_of_fin_place_lem_104 w x
  have hy1 := witt_subspace_le_of_fin_place_lem_104 w y
  have hR1 := witt_subspace_le_of_fin_place_lem_104 w R
  by_cases hc : w (c : ℚ) = 1
  · have hsum : (c : ℚ) = x * h_step_hyp_21518 + y * h_step_hyp_27172 := by exact_mod_cast h_deriv_eq_hyp_12.symm
    have hle := FinitePlace.add_le w ((x : ℚ) * h_step_hyp_21518)   ((y : ℚ) * h_step_hyp_27172)
    rw [← hsum, hc] at hle
    have hX : w ((x : ℚ) * h_step_hyp_21518) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hx1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (witt_subspace_le_of_fin_place_lem_104                     w _))
    have hY : w ((y : ℚ) * h_step_hyp_27172) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hy1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (witt_subspace_le_of_fin_place_lem_104                     w _))
    have matrix_linear_le_lem_796 : w ((x : ℚ) * h_step_hyp_21518) = 1 ∨ w ((y : ℚ)  * h_step_hyp_27172) = 1 := by
      by_contra! h
      have := max_lt (lt_of_le_of_ne hX h.1) (lt_of_le_of_ne hY h.2)
      linarith
    rcases matrix_linear_le_lem_796 with h | h
    · obtain ⟨hxu, h_diff_hyp_60⟩ := witt_subspace_eq_of_fin_place_lem_82                     w h
      by_cases h_step_hyp_306 : w (y : ℚ) = 1
      · refine ⟨1, fun _ => h_step_hyp_306, ?_⟩
        show w (R : ℚ) ≤ w (-(h_step_hyp_21518 : ℚ) / y)
        rw [neg_div, map_neg_eq_map, map_div₀, h_diff_hyp_60,    h_step_hyp_306, div_one]
        exact hR1
      · have hy' := witt_subspace_eq_of_fin_place_lem_32 w h_step_hyp_306
        refine ⟨3, fun _ => by simpa using hy', ?_⟩
        show w (R : ℚ) ≤ w (-(h_step_hyp_21518 : ℚ) / (y + 1))
        rw [neg_div, map_neg_eq_map, map_div₀, h_diff_hyp_60,    hy', div_one]
        exact hR1
    · obtain ⟨h_step_hyp_306, h_step_hyp_26326⟩ := witt_subspace_eq_of_fin_place_lem_82                 w h
      by_cases hxu : w (x : ℚ) = 1
      · refine ⟨0, fun _ => hxu, ?_⟩
        show w (R : ℚ) ≤ w ((h_step_hyp_27172 : ℚ) / x)
        rw [map_div₀, h_step_hyp_26326, hxu, div_one]
        exact hR1
      · have hx' := witt_subspace_eq_of_fin_place_lem_32 w hxu
        refine ⟨2, fun _ => by simpa using hx', ?_⟩
        show w (R : ℚ) ≤ w ((h_step_hyp_27172 : ℚ) / (x + 1))
        rw [map_div₀, h_step_hyp_26326, hx', div_one]
        exact hR1
  · have key := witt_subspace_le_of_fin_place_lem_80 w log_height_le_lem_26
    by_cases hxy : w (h_step_hyp_21518 : ℚ) ≤ w (h_step_hyp_27172 : ℚ)
    · refine ⟨0, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w ((h_step_hyp_27172 : ℚ) / x)
      rw [map_div₀]
      exact (key.trans (max_le hxy le_rfl)).trans (le_div_self (apply_nonneg w _) hxw hx1)
    · refine ⟨1, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w (-(h_step_hyp_21518 : ℚ) / y)
      rw [neg_div, map_neg_eq_map, map_div₀]
      exact (key.trans (max_le le_rfl (le_of_not_ge hxy))).trans (le_div_self (apply_nonneg w _) hyw hy1)

private lemma log_abs_ne_zero_lem_8 {n : ℕ} (hn : 1 ≤ n) {x y h_step_hyp_21518 h_step_hyp_27172 : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h_log_height_hyp_54 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(h_step_hyp_21518 : ℝ)| |(h_step_hyp_27172 : ℝ)|) :
    ∃ i : Fin 4, ![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] i ≠ 0 ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B ≤
      Real.log |(((![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] i : ℚ)) : ℝ)| := by
  have hxa : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  have hya : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
  have h_step_hyp_48178 : |(x : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_left _ _
  have h_step_hyp_10622 : |(y : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := hxa.trans h_step_hyp_48178
  have prop_fld_1538 : (0 : ℝ) < max |(x : ℝ)| |(y : ℝ)| := zero_lt_one.trans_le hM1
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ max |(h_step_hyp_21518 : ℝ)| |(h_step_hyp_27172 : ℝ)| := le_max_of_le_left (abs_nonneg _)
  have h_le_hyp_7698 : 0 < B * max |(h_step_hyp_21518 : ℝ)| |(h_step_hyp_27172 : ℝ)| := zero_lt_one.trans_le ((one_le_pow₀ hM1).trans h_log_height_hyp_54)
  have hG : (0 : ℝ) < max |(h_step_hyp_21518 : ℝ)| |(h_step_hyp_27172 : ℝ)| := by
    rcases h_ne_zero_hyp_1506.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h_le_hyp_7698; exact absurd h_le_hyp_7698 (lt_irrefl 0)
  have hB : 0 < B := by
    by_contra! h
    nlinarith
  have diff_on_diff_exists_lem_8 : ((n : ℝ) - 1) * Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
      Real.log B + Real.log (max |(h_step_hyp_21518 : ℝ)| |(h_step_hyp_27172 : ℝ)|) := by
    have h := Real.log_le_log (pow_pos prop_fld_1538 _) h_log_height_hyp_54
    rw [Real.log_pow, Real.log_mul hB.ne' hG.ne', Nat.cast_sub hn, Nat.cast_one] at h
    exact h
  have main : ∀ t : ℝ, max |(h_step_hyp_21518 : ℝ)| |(h_step_hyp_27172 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ t →
      ((n : ℝ) - 2) * Real.log (max |(x : ℝ)| |(y : ℝ)|) - Real.log B ≤ Real.log t := by
    intro t ht
    have h1 := Real.log_le_log (div_pos hG prop_fld_1538) ht
    rw [Real.log_div hG.ne' prop_fld_1538.ne'] at h1
    linarith
  by_cases h : |(h_step_hyp_21518 : ℝ)| ≤ |(h_step_hyp_27172 : ℝ)|
  · have hq : max |(h_step_hyp_21518 : ℝ)| |(h_step_hyp_27172 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |(((h_step_hyp_27172 : ℚ) / x : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, max_eq_right h]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hxa) h_step_hyp_48178
    refine ⟨0, ?_, main _ hq⟩
    show (h_step_hyp_27172 : ℚ) / x ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG prop_fld_1538))
  · have hq : max |(h_step_hyp_21518 : ℝ)| |(h_step_hyp_27172 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |((-(h_step_hyp_21518 : ℚ) / y : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, abs_neg, max_eq_left (le_of_not_ge h)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hya) h_step_hyp_10622
    refine ⟨1, ?_, main _ hq⟩
    show -(h_step_hyp_21518 : ℚ) / y ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG prop_fld_1538))

theorem inf_place_fin_place_exists_of_abs_lem_2 {n : ℕ} (hn : 1 ≤ n) {x y h_step_hyp_21518 h_step_hyp_27172 c R : ℤ} {B : ℝ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hR : R ≠ 0) (h_deriv_eq_hyp_12 : x * h_step_hyp_21518 + y * h_step_hyp_27172 = c) (log_height_le_lem_26 : ∀ q : ℤ, q ∣ h_step_hyp_21518 → q ∣ h_step_hyp_27172 → q ∣ R)
    (h_log_height_hyp_54 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(h_step_hyp_21518 : ℝ)| |(h_step_hyp_27172 : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ v, ![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] (a v) ≠ 0) ∧
      (∀ w, ![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] (b w) ≠ 0) ∧
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        infPlaceFinPlaceFinrankDef (fun v => ![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] (a v))
          (fun w => ![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] (b w)) := by
  classical
  obtain ⟨i₀, h_step_hyp_3214, hi₀⟩ := log_abs_ne_zero_lem_8 hn hx hy h_log_height_hyp_54
  choose b hb using fun w : FinitePlace ℚ => witt_subspace_exists_of_fin_place_lem_6 w hx hy hR h_deriv_eq_hyp_12 log_height_le_lem_26
  refine ⟨fun _ => i₀, b, fun _ => h_step_hyp_3214, fun w => (hb w).1, fun w hw => (hb w).2.1 hw, ?_⟩
  have h_step_hyp_36754 : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  have h_step_hyp_37910 : ∑ᶠ w : FinitePlace ℚ, Real.log (w (R : ℚ)) = -Real.log |(R : ℝ)| := by
    rw [← Real.log_finprod (fun w => FinitePlace.pos_iff.2 h_step_hyp_36754), FinitePlace.prod_eq_inv_abs_norm h_step_hyp_36754,
      Algebra.norm_self, MonoidHom.id_apply]
    push_cast
    rw [Real.log_inv]
  have hfin : -Real.log |(R : ℝ)| ≤ ∑ᶠ w : FinitePlace ℚ,
      Real.log (w (![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] (b w))) := by
    rw [← h_step_hyp_37910]
    refine finsum_le_finsum ?_ ?_ fun w => (hb w).2.2
    · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h_step_hyp_36754) fun w hw => ?_
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      exact fun h => hw (by rw [h, Real.log_one])
    · have hS : ∀ i : Fin 4, (Function.support fun w : FinitePlace ℚ =>
          Real.log (w (![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] i))).Finite := by
        intro i
        by_cases h0 : ![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] i = 0
        · simp [h0]
        · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
          simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
          exact fun h => hw (by rw [h, Real.log_one])
      exact (Set.finite_iUnion hS).subset fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have h_step_hyp_6248 : (default : InfinitePlace ℚ).mult = 1 := by
    exact InfinitePlace.mult_isReal ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  rw [infPlaceFinPlaceFinrankDef, Fintype.sum_unique, h_step_hyp_6248, Module.finrank_self, Nat.cast_one, one_mul, div_one,
    Rat.infinitePlace_apply]
  dsimp only
  rw [Rat.cast_abs]
  linarith

theorem inf_place_fin_place_exists_of_abs_lem {n : ℕ} (hn : 1 ≤ n) {x y h_step_hyp_21518 h_step_hyp_27172 c R : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (h_deriv_eq_hyp_12 : x * h_step_hyp_21518 + y * h_step_hyp_27172 = c) (log_height_le_lem_26 : ∀ q : ℤ, q ∣ h_step_hyp_21518 → q ∣ h_step_hyp_27172 → q ∣ R)
    (h_log_height_hyp_54 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(h_step_hyp_21518 : ℝ)| |(h_step_hyp_27172 : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        infPlaceFinPlaceFinrankDef (fun v => ![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] (a v))
          (fun w => ![(h_step_hyp_27172 : ℚ) / x, -h_step_hyp_21518 / y, h_step_hyp_27172 / (x + 1), -h_step_hyp_21518 / (y + 1)] (b w)) := by
  obtain ⟨a, b, -, -, h⟩ := inf_place_fin_place_exists_of_abs_lem_2 hn hx hy hR h_deriv_eq_hyp_12 log_height_le_lem_26 h_log_height_hyp_54
  exact ⟨a, b, h⟩
end Corollaries.Integral
